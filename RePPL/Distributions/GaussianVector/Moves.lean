import RePPL.Distributions.GaussianVector.Density
import Problib.Analysis.Gaussian.Network.Marginal

/-! # Network moves as Church code

Each move is a pure function on a network's rows, the list `List RowTy` that
`networkDraw` draws from, and each has an `eval` equation at any rows:

- `reverseAtFn i` reverses nodes `i` and `i + 1` (Problib's `reverseRows`).
- `dropSinkFn` drops the last node (Problib's `Network.init`).
- `dropNodeFn i` sinks node `i` past every later node and drops it
  (`Network.dropNode`).
- `marginalFn keep` drops every node whose flag is clear, last first
  (`Network.marginal`).

At the rows of a network the moves are the network's own, so drawing from
`marginalFn keep rows` draws the kept coordinates (`Network.marginal_law`).

Every position is a count. A fold carries it forward through a continuation
and compares it with `natEq`, so no move reads a ragged row as anything but
rows.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Functions
open Problib Problib.Real
open Problib.Measure.Real (Carrier)
open Problib.Real.Construction.Dedekind (add mul sub div neg lt zero)
open Problib.Analysis.Gaussian (Row Network reverseRows)

/-! ### Acting on two adjacent positions -/

section Pair

variable {α : Type}

/-- `values` with positions `i` and `i + 1` replaced by `first a b` and
`second a b`, and every later entry mapped by `later`. A list with no position
`i + 1` is unchanged. -/
def pairAt (index : Nat) (first second : α → α → α) (later : α → α) (values : List α) :
    List α :=
  match values.drop index with
  | held :: next :: back => values.take index ++ first held next :: second held next :: back.map later
  | _ => values

theorem pairAt_nil (index : Nat) (first second : α → α → α) (later : α → α) :
    pairAt index first second later [] = [] := by
  simp [pairAt]

theorem pairAt_cons (index : Nat) (first second : α → α → α) (later : α → α) (value : α)
    (values : List α) :
    pairAt (index + 1) first second later (value :: values) =
      value :: pairAt index first second later values := by
  unfold pairAt
  rw [List.drop_succ_cons, List.take_succ_cons]
  rcases dropped : values.drop index with _ | ⟨held, _ | ⟨next, back⟩⟩ <;> rfl

/-- One step of the Church fold: the position reached, and whether the fold
is before position `i`, holds the entry at `i`, or is past both. -/
def pairStep (index : Nat) (first second : α → α → α) (later : α → α) (value : α)
    (rest : Nat × (Bool ⊕ α) → List α) (state : Nat × (Bool ⊕ α)) : List α :=
  match state.2 with
  | .inl after =>
      match after with
      | true => later value :: rest (Nat.succ state.1, .inl true)
      | false =>
          match Nat.beq state.1 index with
          | true => rest (Nat.succ state.1, .inr value)
          | false => value :: rest (Nat.succ state.1, .inl false)
  | .inr held => first held value :: second held value :: rest (Nat.succ state.1, .inl true)

/-- The end of the fold: an entry still held is kept. -/
def pairFinish (state : Nat × (Bool ⊕ α)) : List α :=
  match state.2 with
  | .inl _ => []
  | .inr held => [held]

variable (index : Nat) (first second : α → α → α) (later : α → α)

private theorem pairWalk_after :
    ∀ (values : List α) (position : Nat),
      values.foldr (pairStep index first second later) pairFinish (position, .inl true) =
        values.map later
  | [], _ => rfl
  | value :: values, position => by
      change later value :: _ = _
      rw [pairWalk_after values]
      rfl

private theorem pairWalk_held (values : List α) (position : Nat) (held : α) :
    values.foldr (pairStep index first second later) pairFinish (position, .inr held) =
      match values with
      | [] => [held]
      | next :: back => first held next :: second held next :: back.map later := by
  cases values with
  | nil => rfl
  | cons next back =>
      change first held next :: second held next :: _ = _
      rw [pairWalk_after]

private theorem pairWalk_before :
    ∀ (values : List α) (position : Nat), position ≤ index →
      values.foldr (pairStep index first second later) pairFinish (position, .inl false) =
        pairAt (index - position) first second later values
  | [], _, _ => (pairAt_nil _ _ _ _).symm
  | value :: values, position, below => by
      change (match Nat.beq position index with
        | true => _
        | false => _) = _
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        change values.foldr (pairStep index first second later) pairFinish
          (Nat.succ index, .inr value) = _
        rw [pairWalk_held]
        cases values <;> rfl
      · rw [natBeq_of_ne reached,
          show index - position = (index - Nat.succ position) + 1 by omega, pairAt_cons]
        exact congrArg (List.cons value) (pairWalk_before values (Nat.succ position) (by omega))

theorem pairWalk (values : List α) :
    values.foldr (pairStep index first second later) pairFinish (0, .inl false) =
      pairAt index first second later values :=
  pairWalk_before index first second later values 0 (Nat.zero_le _)

end Pair

/-! ### The pair fold as Church code -/

section PairCode

variable {c : Ctx}

/-- The fold's state: the position reached, and `inl false` before position
`i`, `inr a` holding the entry at `i`, `inl true` past both. -/
abbrev PairState (α : Ty) : Ty := .product .nat (.sum .bool α)

/-- `pairAt` as Church code: `pairAtFn first second later i values`. -/
def pairAtFn {α : Ty} :
    Val c (.arrow (.arrow α (.arrow α α)) (.arrow (.arrow α (.arrow α α)) (.arrow (.arrow α α)
      (.arrow .nat (.arrow (.list α) (.list α)))))) :=
  .lam (.lam (.lam (.lam (.lam
    -- context: values, index, later, second, first
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: state, rest, value, values, index, later, second, first
        (.valueSumCases (.projectSecond (.var .head))
          -- context: after, state, rest, value, values, index, later, second, first
          (.ite (.var .head)
            (.listCons (.app (.var (.tail (.tail (.tail (.tail (.tail (.tail .head)))))))
                (.var (.tail (.tail (.tail .head)))))
              (.app (.var (.tail (.tail .head)))
                (.pair (next (.projectFirst (.var (.tail .head)))) (.inl (.bool true)))))
            (.ite (.natEq (.projectFirst (.var (.tail .head)))
                (.var (.tail (.tail (.tail (.tail (.tail .head)))))))
              (.app (.var (.tail (.tail .head)))
                (.pair (next (.projectFirst (.var (.tail .head)))) (.inr (.var (.tail (.tail (.tail .head)))))))
              (.listCons (.var (.tail (.tail (.tail .head))))
                (.app (.var (.tail (.tail .head)))
                  (.pair (next (.projectFirst (.var (.tail .head)))) (.inl (.bool false)))))))
          -- context: held, state, rest, value, values, index, later, second, first
          (.listCons
            (.app (.app (.var (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail .head)))))))))
              (.var .head)) (.var (.tail (.tail (.tail .head)))))
            (.listCons
              (.app (.app (.var (.tail (.tail (.tail (.tail (.tail (.tail (.tail .head))))))))
                (.var .head)) (.var (.tail (.tail (.tail .head)))))
              (.app (.var (.tail (.tail .head)))
                (.pair (next (.projectFirst (.var (.tail .head)))) (.inl (.bool true))))))))))
      (.lam (.valueSumCases (.projectSecond (.var .head)) .listNil (.listCons (.var .head) .listNil)))
      (.var .head))
      (.pair (.nat 0) (.inl (.bool false))))))))

/-- The next position, read from the state one binder up. -/
theorem next_state_eval {bound state : Ty} {Γ : Ctx} (total : state.total = true)
    (pure : Pure (next (.projectFirst (.var (.tail .head))) :
      Val (bound :: .product .nat state :: Γ) .nat))
    (env : Env base (bound :: .product .nat state :: Γ)) :
    (next (.projectFirst (.var (.tail .head))) :
      Val (bound :: .product .nat state :: Γ) .nat).eval base pure env = Nat.succ env.2.1.1 :=
  next_eval _ pure (by simp [Ch.Pure, Phrase.admitted, Ty.total, total]) env

theorem pairAtFn_eval {α : Ty} (total : α.total = true) (pure : Pure (pairAtFn (c := c) (α := α))) (env : Env base c)
    (first second : α.denote base → α.denote base → α.denote base)
    (later : α.denote base → α.denote base) (index : Nat) (values : List (α.denote base)) :
    (pairAtFn (c := c) (α := α)).eval base pure env first second later index values =
      pairAt index first second later values := by
  revert pure
  unfold pairAtFn
  intro pure
  have stateTotal : (Ty.sum .bool α).total = true := by simp [Ty.total, total]
  simp only [Phrase.eval, Var.get, next_state_eval stateTotal, BinaryOp.eval]
  refine Eq.trans ?_ (pairWalk index first second later values)
  have sameStep : ∀ {step step' : α.denote base → (Nat × (Bool ⊕ α.denote base) → List (α.denote base)) →
      Nat × (Bool ⊕ α.denote base) → List (α.denote base)}
      {finish finish' : Nat × (Bool ⊕ α.denote base) → List (α.denote base)},
      step = step' → finish = finish' →
        List.foldr step finish values (0, .inl false) = List.foldr step' finish' values (0, .inl false) := by
    intro _ _ _ _ stepEqual finishEqual
    rw [stepEqual, finishEqual]
  apply sameStep
  · funext value rest state
    rcases state with ⟨position, (_ | _) | held⟩ <;> simp only [pairStep]
    cases Nat.beq position index <;> simp only
  · funext state
    rcases state with ⟨position, after | held⟩ <;> simp only [pairFinish]

end PairCode

/-! ### Moves as pair actions -/

section Facts

open Problib.Analysis.Gaussian (swapAt reverseFirst reverseSecond)

theorem reverseRows_pairAt (index : Nat) (rows : List Row) :
    reverseRows index rows =
      pairAt index (reverseFirst index) (reverseSecond index) (Row.swapColumns index) rows := by
  unfold reverseRows pairAt
  rcases dropped : rows.drop index with _ | ⟨first, _ | ⟨second, back⟩⟩ <;> simp only

theorem swapAt_pairAt {α : Type} :
    ∀ (index : Nat) (values : List α),
      swapAt index values = pairAt index (fun _ next => next) (fun held _ => held) id values
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, held :: next :: back => by simp [swapAt, pairAt]
  | _ + 1, [] => (pairAt_nil _ _ _ _).symm
  | index + 1, value :: values => by
      rw [pairAt_cons, ← swapAt_pairAt index values]
      rfl

/-- A map that carries each action carries the pair action. -/
theorem pairAt_map {α β : Type} (function : α → β) (index : Nat) {first second : α → α → α}
    {later : α → α} {first' second' : β → β → β} {later' : β → β}
    (firstMap : ∀ held next, function (first held next) = first' (function held) (function next))
    (secondMap : ∀ held next, function (second held next) = second' (function held) (function next))
    (laterMap : ∀ value, function (later value) = later' (function value)) (values : List α) :
    (pairAt index first second later values).map function =
      pairAt index first' second' later' (values.map function) := by
  unfold pairAt
  rw [← List.map_drop, ← List.map_take]
  rcases dropped : values.drop index with _ | ⟨held, _ | ⟨next, back⟩⟩
  · simp only [List.map_nil]
  · simp only [List.map_cons, List.map_nil]
  · simp only [List.map_append, List.map_cons, List.map_map, firstMap, secondMap]
    congr 3
    exact List.map_congr_left fun value _ => laterMap value

end Facts

/-! ### Reading by position -/

section Position

variable {c : Ctx}

/-- `entry values i`: the fold stops at position `i`, zero past the end. -/
def entryAtFn : Val c (.arrow .nat (.arrow (.list .real) .real)) :=
  .lam (.lam (.app (.listFold
    (.lam (.lam (.lam
      -- context: position, rest, value, values, index
      (.ite (.natEq (.var .head) (.var (.tail (.tail (.tail (.tail .head))))))
        (.var (.tail (.tail .head)))
        (.app (.var (.tail .head)) (next (.var .head)))))))
    (.lam (.real 0)) (.var .head)) (.nat 0)))

/-- `values.take i`: the fold stops at position `i`. -/
def takeFn : Val c (.arrow .nat (.arrow (.list .real) (.list .real))) :=
  .lam (.lam (.app (.listFold
    (.lam (.lam (.lam
      -- context: position, rest, value, values, index
      (.ite (.natEq (.var .head) (.var (.tail (.tail (.tail (.tail .head))))))
        .listNil
        (.listCons (.var (.tail (.tail .head))) (.app (.var (.tail .head)) (next (.var .head))))))))
    (.lam .listNil) (.var .head)) (.nat 0)))

private theorem entryWalk (index : Nat) :
    ∀ (values : List Carrier) (position : Nat), position ≤ index →
      values.foldr (fun value rest position =>
          match Nat.beq position index with
          | true => value
          | false => rest (Nat.succ position))
        (fun _ => zero) position = Problib.Analysis.Gaussian.entry values (index - position)
  | [], _, _ => by simp [Problib.Analysis.Gaussian.entry]
  | value :: values, position, below => by
      simp only [List.foldr_cons]
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        rfl
      · rw [natBeq_of_ne reached, entryWalk index values (Nat.succ position) (by omega),
          show index - position = (index - Nat.succ position) + 1 by omega]
        simp [Problib.Analysis.Gaussian.entry]

private theorem takeWalk (index : Nat) :
    ∀ (values : List Carrier) (position : Nat), position ≤ index →
      values.foldr (fun value rest position =>
          match Nat.beq position index with
          | true => []
          | false => value :: rest (Nat.succ position))
        (fun _ => []) position = values.take (index - position)
  | [], _, _ => by simp
  | value :: values, position, below => by
      simp only [List.foldr_cons]
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        rfl
      · rw [natBeq_of_ne reached, takeWalk index values (Nat.succ position) (by omega),
          show index - position = (index - Nat.succ position) + 1 by omega]
        rfl

theorem entryAtFn_eval (pure : Pure (entryAtFn (c := c))) (env : Env base c) (index : Nat)
    (values : List Carrier) :
    (entryAtFn (c := c)).eval base pure env index values =
      Problib.Analysis.Gaussian.entry values index := by
  revert pure
  unfold entryAtFn
  intro pure
  simp only [Phrase.eval, Var.get, next_head_eval, BinaryOp.eval, realLiteral_zero]
  refine Eq.trans ?_ (entryWalk index values 0 (Nat.zero_le _))
  have sameStep : ∀ {step step' : Carrier → (Nat → Carrier) → Nat → Carrier}
      {finish finish' : Nat → Carrier}, step = step' → finish = finish' →
        List.foldr step finish values 0 = List.foldr step' finish' values 0 := by
    intro _ _ _ _ stepEqual finishEqual
    rw [stepEqual, finishEqual]
  apply sameStep
  · funext value rest position
    cases Nat.beq position index <;> simp only
  · rfl

theorem takeFn_eval (pure : Pure (takeFn (c := c))) (env : Env base c) (index : Nat)
    (values : List Carrier) :
    (takeFn (c := c)).eval base pure env index values = values.take index := by
  revert pure
  unfold takeFn
  intro pure
  simp only [Phrase.eval, Var.get, next_head_eval, BinaryOp.eval]
  refine Eq.trans ?_ (takeWalk index values 0 (Nat.zero_le _))
  have sameStep : ∀ {step step' : Carrier → (Nat → List Carrier) → Nat → List Carrier}
      {finish finish' : Nat → List Carrier}, step = step' → finish = finish' →
        List.foldr step finish values 0 = List.foldr step' finish' values 0 := by
    intro _ _ _ _ stepEqual finishEqual
    rw [stepEqual, finishEqual]
  apply sameStep
  · funext value rest position
    cases Nat.beq position index <;> simp only
  · rfl

end Position

/-! ### Reversing two rows -/

section Rows

variable {c : Ctx}

/-- Row `i + 1`'s coefficient on node `i`. -/
def rowSlope (index : Val c .nat) (second : Val c RowTy) : Val c .real :=
  .app (.app entryAtFn index) (.projectFirst (.projectSecond second))

def rowVariance (row : Val c RowTy) : Val c .positive := .projectSecond (.projectSecond row)

/-- Problib's `reverseFirst`: the old node `i + 1` regressed on the nodes
before `i`. Its variance `q + c² p` is positive at positive variances, so the
fallback is never read. -/
def firstRow (index : Val c .nat) (first second : Val c RowTy) : Val c RowTy :=
  .pair (.realAdd (.projectFirst second) (.realMul (rowSlope index second) (.projectFirst first)))
    (.pair
      (.app (.app (.app combineFn (rowSlope index second))
        (.app (.app takeFn index) (.projectFirst (.projectSecond second))))
        (.projectFirst (.projectSecond first)))
      (.valueSumCases
        (.toPositive (.realAdd (.positiveToReal (rowVariance second))
          (.realMul (.realMul (rowSlope index second) (rowSlope index second))
            (.positiveToReal (rowVariance first)))))
        positiveOne (.var .head)))

/-- The gain `p c / s` of the old node `i` on the old node `i + 1`. -/
def rowGain (index : Val c .nat) (first second : Val c RowTy) : Val c .real :=
  .realDivPositive (.realMul (.positiveToReal (rowVariance first)) (rowSlope index second))
    (rowVariance (firstRow index first second))

/-- Problib's `reverseSecond`: the old node `i` regressed on the nodes before
`i` and on the old node `i + 1`. -/
def secondRow (index : Val c .nat) (first second : Val c RowTy) : Val c RowTy :=
  .pair
    (.realSub (.projectFirst first)
      (.realMul (rowGain index first second) (.projectFirst (firstRow index first second))))
    (.pair
      (.app (.app snocFn
        (.app (.app (.app combineFn (.realNeg (rowGain index first second)))
          (.projectFirst (.projectSecond first)))
          (.projectFirst (.projectSecond (firstRow index first second)))))
        (rowGain index first second))
      (.positiveDiv (.positiveMul (rowVariance first) (rowVariance second))
        (rowVariance (firstRow index first second))))

def reverseFirstFn : Val c (.arrow .nat (.arrow RowTy (.arrow RowTy RowTy))) :=
  .lam (.lam (.lam (firstRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head))))

def reverseSecondFn : Val c (.arrow .nat (.arrow RowTy (.arrow RowTy RowTy))) :=
  .lam (.lam (.lam (secondRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head))))

/-- A later row reads the two reversed nodes in swapped columns. -/
def swapColumnsFn : Val c (.arrow .nat (.arrow RowTy RowTy)) :=
  .lam (.lam
    -- context: row, index
    (.pair (.projectFirst (.var .head))
      (.pair
        (.app (.app (.app (.app (.app pairAtFn (.lam (.lam (.var .head))))
          (.lam (.lam (.var (.tail .head))))) (.lam (.var .head))) (.var (.tail .head)))
          (.projectFirst (.projectSecond (.var .head))))
        (.projectSecond (.projectSecond (.var .head))))))

/-- Reverse nodes `i` and `i + 1` of a network's rows. -/
def reverseAtFn : Val c (.arrow .nat (.arrow (.list RowTy) (.list RowTy))) :=
  .lam (.lam
    -- context: rows, index
    (.app (.app (.app (.app (.app pairAtFn (.app reverseFirstFn (.var (.tail .head))))
      (.app reverseSecondFn (.var (.tail .head)))) (.app swapColumnsFn (.var (.tail .head))))
      (.var (.tail .head))) (.var .head)))

open Problib.Analysis.Gaussian (reverseFirst reverseSecond pairSlope pairVariance pairGain
  pairVariance_positive swapAt)

/-- The reversed variance is the pair variance, read as a positive. -/
private theorem toPositive_read {value : Carrier} (positive : lt zero value)
    (read : Ty.positive.denote base) (equal : base.toPositive value = .inr read) :
    read.val = value := by
  rw [show base.toPositive value = .inr ⟨value, positive⟩ from toPositive_of_positive positive]
    at equal
  rw [← Sum.inr.inj equal]

/-- The value `firstRow` evaluates to: Problib's `reverseFirst`, with its
positive variance. -/
noncomputable def firstRowValue (index : Nat) (first second : RowTy.denote base) :
    RowTy.denote base :=
  (add second.1 (mul (Problib.Analysis.Gaussian.entry second.2.1 index) first.1),
    Problib.Analysis.Gaussian.combine (Problib.Analysis.Gaussian.entry second.2.1 index)
      (second.2.1.take index) first.2.1,
    ⟨pairVariance first.2.2.val second.2.2.val (Problib.Analysis.Gaussian.entry second.2.1 index),
      pairVariance_positive first.2.2.property second.2.2.property _⟩)

/-- The value `secondRow` evaluates to: Problib's `reverseSecond`. -/
noncomputable def secondRowValue (index : Nat) (first second : RowTy.denote base) :
    RowTy.denote base :=
  let gain := div (mul first.2.2.val (Problib.Analysis.Gaussian.entry second.2.1 index))
    (firstRowValue index first second).2.2.val
  (sub first.1 (mul gain (firstRowValue index first second).1),
    Problib.Analysis.Gaussian.combine (neg gain) first.2.1 (firstRowValue index first second).2.1 ++
      [gain],
    ⟨div (mul first.2.2.val second.2.2.val) (firstRowValue index first second).2.2.val,
      Problib.Analysis.Gaussian.pairConditional_positive first.2.2.property second.2.2.property _⟩)

theorem toRow_firstRowValue (index : Nat) (first second : RowTy.denote base) :
    toRow (firstRowValue index first second) = reverseFirst index (toRow first) (toRow second) :=
  rfl

theorem toRow_secondRowValue (index : Nat) (first second : RowTy.denote base) :
    toRow (secondRowValue index first second) = reverseSecond index (toRow first) (toRow second) :=
  rfl

theorem firstRow_eval
    (pure : Pure (firstRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head) :
      Val (RowTy :: RowTy :: .nat :: c) RowTy))
    (env : Env base (RowTy :: RowTy :: .nat :: c)) :
    (firstRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head) :
      Val (RowTy :: RowTy :: .nat :: c) RowTy).eval base pure env =
      firstRowValue env.2.2.1 env.2.1 env.1 := by
  revert pure
  unfold firstRow rowSlope rowVariance
  intro pure
  simp only [Phrase.eval, Var.get, BinaryOp.eval, UnaryOp.eval, entryAtFn_eval, takeFn_eval,
    combineFn_eval]
  have positive := pairVariance_positive env.2.1.2.2.property env.1.2.2.property
    (Problib.Analysis.Gaussian.entry env.1.2.1 env.2.2.1)
  split
  · rename_i refused
    cases (toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (toPositive_read positive read equal)
    rw [readValue]
    rfl

theorem secondRow_eval
    (pure : Pure (secondRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head) :
      Val (RowTy :: RowTy :: .nat :: c) RowTy))
    (env : Env base (RowTy :: RowTy :: .nat :: c)) :
    (secondRow (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head) :
      Val (RowTy :: RowTy :: .nat :: c) RowTy).eval base pure env =
      secondRowValue env.2.2.1 env.2.1 env.1 := by
  revert pure
  unfold secondRow rowGain rowSlope rowVariance
  intro pure
  simp only [Phrase.eval, Var.get, BinaryOp.eval, UnaryOp.eval, entryAtFn_eval, combineFn_eval,
    snocFn_eval, firstRow_eval]
  rfl

theorem reverseFirstFn_eval (pure : Pure (reverseFirstFn (c := c))) (env : Env base c)
    (index : Nat) (first second : RowTy.denote base) :
    (reverseFirstFn (c := c)).eval base pure env index first second =
      firstRowValue index first second := by
  revert pure
  unfold reverseFirstFn
  intro pure
  simp only [Phrase.eval, firstRow_eval]

theorem reverseSecondFn_eval (pure : Pure (reverseSecondFn (c := c))) (env : Env base c)
    (index : Nat) (first second : RowTy.denote base) :
    (reverseSecondFn (c := c)).eval base pure env index first second =
      secondRowValue index first second := by
  revert pure
  unfold reverseSecondFn
  intro pure
  simp only [Phrase.eval, secondRow_eval]

theorem swapColumnsFn_eval (pure : Pure (swapColumnsFn (c := c))) (env : Env base c)
    (index : Nat) (row : RowTy.denote base) :
    toRow ((swapColumnsFn (c := c)).eval base pure env index row) =
      Row.swapColumns index (toRow row) := by
  revert pure
  unfold swapColumnsFn
  intro pure
  simp only [Phrase.eval, Var.get, pairAtFn_eval (α := .real) rfl]
  simp only [toRow, Row.swapColumns, swapAt_pairAt]
  rfl

/-- At any rows, `reverseAtFn i` is Problib's `reverseRows i`. -/
@[trust_claim] theorem reverseAtFn_eval (pure : Pure (reverseAtFn (c := c))) (env : Env base c)
    (index : Nat) (rows : List (RowTy.denote base)) :
    ((reverseAtFn (c := c)).eval base pure env index rows).map toRow =
      reverseRows index (rows.map toRow) := by
  revert pure
  unfold reverseAtFn
  intro pure
  simp only [Phrase.eval, Var.get, pairAtFn_eval (α := RowTy) rfl]
  rw [reverseRows_pairAt]
  exact pairAt_map toRow index
    (fun held next => (congrArg toRow (reverseFirstFn_eval _ _ index held next)).trans
      (toRow_firstRowValue index held next))
    (fun held next => (congrArg toRow (reverseSecondFn_eval _ _ index held next)).trans
      (toRow_secondRowValue index held next))
    (fun row => swapColumnsFn_eval _ _ index row) rows

end Rows

/-! ### Dropping a node -/

section Drop

variable {c : Ctx}

/-- `values.dropLast`: the right fold answers `inl ()` at the empty list and
the list without its last entry otherwise. -/
def dropSinkFn {α : Ty} : Val c (.arrow (.list α) (.list α)) :=
  .lam (.valueSumCases
    (.listFold
      (.lam (.lam
        -- context: after, value, values
        (.valueSumCases (.var .head)
          (.inr .listNil)
          (.inr (.listCons (.var (.tail (.tail .head))) (.var .head))))))
      (.inl .unit) (.var .head))
    .listNil (.var .head))

/-- The fold's state: the position reached, whether node `i` has been reached,
and the rows so far. -/
abbrev DropState : Ty := .product .nat (.product .bool (.list RowTy))

/-- Drop node `i`: from position `i` on, reverse each position with the next,
which carries node `i` to the end, then drop the last row. Rows with no node
`i` are unchanged. -/
def dropNodeFn : Val c (.arrow .nat (.arrow (.list RowTy) (.list RowTy))) :=
  .lam (.lam
    -- context: rows, index
    (.app (.lam
      -- context: reverse, rows, index
      (.app (.listFold
        (.lam (.lam (.lam
          -- context: state, rest, row, reverse, rows, index
          (.app (.var (.tail .head))
            (.pair (next (.projectFirst (.var .head)))
              (.pair
                (.ite (.projectFirst (.projectSecond (.var .head))) (.bool true)
                  (.natEq (.projectFirst (.var .head))
                    (.var (.tail (.tail (.tail (.tail (.tail .head))))))))
                (.ite
                  (.ite (.projectFirst (.projectSecond (.var .head))) (.bool true)
                    (.natEq (.projectFirst (.var .head))
                      (.var (.tail (.tail (.tail (.tail (.tail .head))))))))
                  (.app (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head)))
                    (.projectSecond (.projectSecond (.var .head))))
                  (.projectSecond (.projectSecond (.var .head))))))))))
        (.lam (.ite (.projectFirst (.projectSecond (.var .head)))
          (.app dropSinkFn (.projectSecond (.projectSecond (.var .head))))
          (.projectSecond (.projectSecond (.var .head)))))
        (.var (.tail .head)))
        (.pair (.nat 0) (.pair (.bool false) (.var (.tail .head))))))
      reverseAtFn))

/-- Problib's `dropNode` on rows: sink node `i`, then drop the last row. -/
noncomputable def dropNodeRows (index : Nat) (rows : List Row) : List Row :=
  if index < rows.length then
    ((sinkFromList index rows.length).foldl (fun current position => reverseRows position current)
      rows).dropLast
  else rows
where
  /-- Problib's `sinkFrom`. -/
  sinkFromList (index count : Nat) : List Nat := Problib.Analysis.Gaussian.sinkFrom index count

private theorem dropSinkWalk {β : Type} (step : β → Unit ⊕ List β → Unit ⊕ List β)
    (atEmpty : ∀ value after, step value (.inl after) = .inr [])
    (atRest : ∀ value rest, step value (.inr rest) = .inr (value :: rest)) :
    ∀ values : List β,
      values.foldr step (.inl ()) =
        (match values with
          | [] => (.inl () : Unit ⊕ List β)
          | _ :: _ => .inr values.dropLast)
  | [] => rfl
  | [value] => atEmpty value ()
  | value :: next :: rest => by
      rw [List.foldr_cons, dropSinkWalk step atEmpty atRest (next :: rest)]
      exact atRest value _

@[trust_claim] theorem dropSinkFn_eval {α : Ty} (pure : Pure (dropSinkFn (c := c) (α := α))) (env : Env base c)
    (values : List (α.denote base)) :
    (dropSinkFn (c := c) (α := α)).eval base pure env values = values.dropLast := by
  revert pure
  unfold dropSinkFn
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [dropSinkWalk _ (fun _ _ => by simp only) (fun _ _ => by simp only) values]
  cases values <;> simp only [List.dropLast_nil]

end Drop

/-! ### The drop walk -/

section DropWalk

/-- A right fold of continuations whose step ignores the entry is a count of
steps. -/
theorem continue_walk {β γ δ : Type} (body : β → (γ → δ) → γ → δ) (step : γ → γ)
    (finish : γ → δ) (stepped : ∀ value rest state, body value rest state = rest (step state)) :
    ∀ (values : List β) (state : γ),
      values.foldr body finish state = finish (values.foldl (fun state _ => step state) state)
  | [], _ => rfl
  | value :: values, state => by
      rw [List.foldr_cons, stepped, continue_walk body step finish stepped values (step state)]
      rfl

variable {ρ : Type} (index : Nat) (reverse : Nat → List ρ → List ρ)

/-- One step of the drop: from position `i` on, reverse the position with the
next. -/
def dropStep (state : Nat × Bool × List ρ) : Nat × Bool × List ρ :=
  (Nat.succ state.1, state.2.1 || Nat.beq state.1 index,
    cond (state.2.1 || Nat.beq state.1 index) (reverse state.1 state.2.2) state.2.2)

theorem dropWalk_started {β : Type} :
    ∀ (values : List β) (position : Nat) (current : List ρ),
      values.foldl (fun state _ => dropStep index reverse state) (position, true, current) =
        (position + values.length, true,
          (List.range' position values.length).foldl (fun rows place => reverse place rows) current)
  | [], position, current => by simp
  | _ :: values, position, current => by
      rw [List.foldl_cons]
      change values.foldl _ (Nat.succ position, true, reverse position current) = _
      rw [dropWalk_started values (Nat.succ position) (reverse position current),
        List.length_cons, List.range'_succ, List.foldl_cons]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem dropWalk_before {β : Type} :
    ∀ (values : List β) (position : Nat) (current : List ρ), position ≤ index →
      values.foldl (fun state _ => dropStep index reverse state) (position, false, current) =
        if index < position + values.length then
          (position + values.length, true,
            (List.range' index (position + values.length - index)).foldl
              (fun rows place => reverse place rows) current)
        else (position + values.length, false, current)
  | [], position, current, _ => by
      simp only [List.length_nil, Nat.add_zero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rfl
  | _ :: values, position, current, below => by
      rw [List.foldl_cons]
      by_cases reached : position = index
      · change values.foldl _ (Nat.succ position, false || Nat.beq position index,
          cond (false || Nat.beq position index) _ current) = _
        rw [natBeq_of_eq reached, Bool.false_or, Bool.cond_true,
          dropWalk_started index reverse values (Nat.succ position) (reverse position current),
          ite_eq_left_of_eq_true _ _ (eq_true (by simp only [List.length_cons]; omega)), reached]
        simp only [List.length_cons, Nat.succ_eq_add_one,
          show index + (values.length + 1) - index = values.length + 1 by omega,
          List.range'_succ, List.foldl_cons]
        simp only [Nat.add_assoc, Nat.add_comm 1]
      · change values.foldl _ (Nat.succ position, false || Nat.beq position index,
          cond (false || Nat.beq position index) _ current) = _
        rw [natBeq_of_ne reached, Bool.false_or, Bool.cond_false,
          dropWalk_before values (Nat.succ position) current (by omega)]
        simp only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

end DropWalk

/-! ### Dropping a node: evaluation -/

section DropEval

variable {c : Ctx}

open Problib.Analysis.Gaussian (rows_split reverseRows_split reverseRows_short sinkFrom)

theorem length_reverseRows (index : Nat) (rows : List Row) :
    (reverseRows index rows).length = rows.length := by
  by_cases long : index + 1 < rows.length
  · obtain ⟨front, first, second, back, split, counted⟩ := rows_split long
    simp only [split, reverseRows_split first second back counted, List.length_append,
      List.length_cons, List.length_map]
  · rw [reverseRows_short (by omega)]

/-- The next position, read from the state at the head. -/
theorem next_head_state_eval {state : Ty} {Γ : Ctx} (total : state.total = true)
    (pure : Pure (next (.projectFirst (.var .head)) : Val (.product .nat state :: Γ) .nat))
    (env : Env base (.product .nat state :: Γ)) :
    (next (.projectFirst (.var .head)) : Val (.product .nat state :: Γ) .nat).eval base pure env =
      Nat.succ env.1.1 :=
  next_eval _ pure (by simp [Ch.Pure, Phrase.admitted, Ty.total, total]) env

theorem reverseFold_map (pure : Pure (reverseAtFn (c := c))) (env : Env base c) :
    ∀ (positions : List Nat) (rows : List (RowTy.denote base)),
      (positions.foldl (fun current place =>
          (reverseAtFn (c := c)).eval base pure env place current) rows).map toRow =
        positions.foldl (fun current place => reverseRows place current) (rows.map toRow)
  | [], _ => rfl
  | place :: positions, rows => by
      rw [List.foldl_cons, reverseFold_map pure env positions, reverseAtFn_eval]
      rfl

theorem length_reverseFold :
    ∀ (positions : List Nat) (rows : List Row),
      (positions.foldl (fun current place => reverseRows place current) rows).length = rows.length
  | [], _ => rfl
  | place :: positions, rows => by
      rw [List.foldl_cons, length_reverseFold positions, length_reverseRows]

/-- At any rows, `dropNodeFn i` is Problib's `dropNode i` on rows. -/
@[trust_claim] theorem dropNodeFn_eval (pure : Pure (dropNodeFn (c := c))) (env : Env base c) (index : Nat)
    (rows : List (RowTy.denote base)) :
    ((dropNodeFn (c := c)).eval base pure env index rows).map toRow =
      dropNodeRows index (rows.map toRow) := by
  revert pure
  unfold dropNodeFn
  intro pure
  have stateTotal : (Ty.product .bool (.list RowTy)).total = true := rfl
  simp only [Phrase.eval, Var.get, next_head_state_eval stateTotal, BinaryOp.eval]
  rw [continue_walk _ (dropStep index
      ((reverseAtFn (c := .list RowTy :: .nat :: c)).eval base (Pure.right (Pure.right
        (Pure.right (Pure.right pure)))) (rows, index, env))) _ ?stepped]
  case stepped =>
    intro row rest state
    rcases state with ⟨position, started, current⟩
    rcases Bool.eq_false_or_eq_true (Nat.beq position index) with hit | hit <;>
      cases started <;>
      simp only [dropStep, hit, Bool.false_or, Bool.true_or, Bool.cond_true,
        Bool.cond_false]
  rw [dropWalk_before index _ rows 0 rows (Nat.zero_le _), Nat.zero_add]
  by_cases inside : index < rows.length
  · rw [ite_eq_left inside]
    simp only [dropNodeRows, dropNodeRows.sinkFromList, List.length_map, inside, ite_true]
    rw [dropSinkFn_eval, List.map_dropLast]
    refine (congrArg List.dropLast (reverseFold_map (c := .list RowTy :: .nat :: c) _ (rows, index, env) _ rows)).trans ?_
    have split : List.range' index (rows.length - index) =
        Problib.Analysis.Gaussian.sinkFrom index rows.length ++ [rows.length - 1] := by
      rw [show rows.length - index = rows.length - 1 - index + 1 by omega, List.range'_concat]
      simp only [Problib.Analysis.Gaussian.sinkFrom, Nat.one_mul]
      congr 2
      omega
    rw [split, List.foldl_append, List.foldl_cons, List.foldl_nil,
      reverseRows_short (by rw [length_reverseFold, List.length_map]; omega)]
  · rw [ite_eq_right inside]
    simp only [dropNodeRows, List.length_map, inside, ite_false]

end DropEval

section Marginal

variable {c : Ctx}

/-- Problib's `reverseAlong` on rows. -/
theorem reverseAlong_rows :
    ∀ (word : List Nat) (network : Network),
      (network.reverseAlong word).rows =
        word.foldl (fun current place => reverseRows place current) network.rows
  | [], _ => rfl
  | place :: word, network => reverseAlong_rows word (network.reverseAt place)

theorem dropNode_rows (network : Network) (index : Nat) :
    (network.dropNode index).rows = dropNodeRows index network.rows := by
  unfold Network.dropNode dropNodeRows Network.length
  split
  · exact congrArg List.dropLast (reverseAlong_rows _ _)
  · rfl

/-- Problib's `marginal` on rows. -/
@[trust_claim] theorem marginal_rows (keep : List Bool) (network : Network) :
    (network.marginal keep).rows =
      (Problib.Analysis.Gaussian.dropped keep).foldl
        (fun current index => dropNodeRows index current) network.rows := by
  unfold Network.marginal
  generalize Problib.Analysis.Gaussian.dropped keep = positions
  induction positions generalizing network with
  | nil => rfl
  | cons index positions induction =>
      rw [List.foldl_cons, List.foldl_cons, induction, dropNode_rows]

/-- The positions whose flag is clear, ascending. -/
def droppedFn : Val c (.arrow (.list .bool) (.list .nat)) :=
  .lam (.app (.listFold
    (.lam (.lam (.lam
      -- context: position, rest, flag, keep
      (.ite (.var (.tail (.tail .head)))
        (.app (.var (.tail .head)) (next (.var .head)))
        (.listCons (.var .head) (.app (.var (.tail .head)) (next (.var .head))))))))
    (.lam .listNil) (.var .head)) (.nat 0))

private theorem droppedWalk :
    ∀ (keep : List Bool) (position : Nat),
      keep.foldr (fun flag rest position =>
          match flag with
          | true => rest (Nat.succ position)
          | false => position :: rest (Nat.succ position))
        (fun _ => []) position = Problib.Analysis.Gaussian.droppedFrom keep position
  | [], _ => rfl
  | true :: keep, position => droppedWalk keep (Nat.succ position)
  | false :: keep, position => congrArg (position :: ·) (droppedWalk keep (Nat.succ position))

@[trust_claim] theorem droppedFn_eval (pure : Pure (droppedFn (c := c))) (env : Env base c) (keep : List Bool) :
    (droppedFn (c := c)).eval base pure env keep =
      Problib.Analysis.Gaussian.droppedFrom keep 0 := by
  revert pure
  unfold droppedFn
  intro pure
  simp only [Phrase.eval, Var.get, next_head_eval]
  refine Eq.trans ?_ (droppedWalk keep 0)
  have sameStep : ∀ {step step' : Bool → (Nat → List Nat) → Nat → List Nat}
      {finish finish' : Nat → List Nat}, step = step' → finish = finish' →
        List.foldr step finish keep 0 = List.foldr step' finish' keep 0 := by
    intro _ _ _ _ stepEqual finishEqual
    rw [stepEqual, finishEqual]
  apply sameStep
  · funext flag rest position
    cases flag <;> simp only
  · rfl

/-- The marginal on the rows whose flag is set: drop each clear position,
last first. -/
def marginalFn : Val c (.arrow (.list .bool) (.arrow (.list RowTy) (.list RowTy))) :=
  .lam (.lam
    -- context: rows, keep
    (.listFold
      (.lam (.lam
        -- context: current, place, rows, keep
        (.app (.app dropNodeFn (.var (.tail .head))) (.var .head))))
      (.var .head)
      (.app droppedFn (.var (.tail .head)))))

private theorem marginalWalk {β : Type} (drop : Nat → List β → List β) (toRow' : β → Row)
    (dropped : ∀ index current,
      (drop index current).map toRow' = dropNodeRows index (current.map toRow')) :
    ∀ (positions : List Nat) (rows : List β),
      (positions.foldr drop rows).map toRow' =
        positions.reverse.foldl (fun current index => dropNodeRows index current)
          (rows.map toRow')
  | [], _ => rfl
  | index :: positions, rows => by
      rw [List.foldr_cons, dropped, marginalWalk drop toRow' dropped positions rows,
        List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[trust_claim] theorem marginalFn_eval (pure : Pure (marginalFn (c := c))) (env : Env base c) (keep : List Bool)
    (rows : List (RowTy.denote base)) :
    ((marginalFn (c := c)).eval base pure env keep rows).map toRow =
      (Problib.Analysis.Gaussian.dropped keep).foldl
        (fun current index => dropNodeRows index current) (rows.map toRow) := by
  revert pure
  unfold marginalFn
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [droppedFn_eval]
  exact marginalWalk _ toRow (fun index current => dropNodeFn_eval _ _ index current) _ rows

/-- At rows that read as a network, `marginalFn keep` reads as its marginal. -/
@[trust_claim] theorem marginalFn_network (pure : Pure (marginalFn (c := c))) (env : Env base c)
    (keep : List Bool) (rows : List (RowTy.denote base)) (network : Network)
    (shaped : rows.map toRow = network.rows) :
    ((marginalFn (c := c)).eval base pure env keep rows).map toRow =
      (network.marginal keep).rows := by
  rw [marginalFn_eval, marginal_rows, shaped]

end Marginal

end RePPL.Distributions.GaussianVector
