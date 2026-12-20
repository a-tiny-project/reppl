module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Distributions.GaussianVector.NetworkLaw
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Notation
public import Probability.Analysis.Gaussian.Network.Marginal
meta import RePPL.Ch.Surface.Notation

@[expose] public section

/-! # Network moves as Church code

Each move is a pure function on a network's rows, the list `List RowTy` that
`networkDraw` draws from, and each has an `eval` equation at any rows:

- `reverseAtFn i` reverses nodes `i` and `i + 1` (Probability's `reverseRows`).
- `dropSinkFn` drops the last node (Probability's `Network.init`).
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

namespace RePPL.Distributions.GaussianVector.Moves

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base
open RePPL.Distributions.Functions.List
open Probability Probability.Real
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul sub div neg lt zero)
open Probability.Analysis.Gaussian (Row Network reverseRows)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)

/-! ### Acting on two adjacent positions -/

section Pair

variable {α : Type}

/-- `values` with positions `i` and `i + 1` replaced by `first a b` and
`second a b`, and every later entry mapped by `later`. A list with no position
`i + 1` is unchanged. -/
def pairAt (index : Nat) (first second : α → α → α) (later : α → α) (values : List α) : List α :=
  match values.drop index with
  | held :: next :: back =>
      values.take index ++ first held next :: second held next :: back.map later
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

def pairStep (index : Nat) (first second : α → α → α) (later : α → α) (value : α)
    (rest : α ⊕ (Unit ⊕ Nat) → List α) (state : α ⊕ (Unit ⊕ Nat)) : List α :=
  match state with
  | .inl held => first held value :: second held value :: rest (.inr (.inl ()))
  | .inr (.inl _) => later value :: rest state
  | .inr (.inr position) =>
      match Nat.beq position index with
      | true => rest (.inl value)
      | false => value :: rest (.inr (.inr (Nat.succ position)))

def pairFinish (state : α ⊕ (Unit ⊕ Nat)) : List α :=
  match state with
  | .inl held => [held]
  | .inr _ => []

variable (index : Nat) (first second : α → α → α) (later : α → α)

private theorem pairWalk_after :
    ∀ (values : List α),
      values.foldr (pairStep index first second later) pairFinish (.inr (.inl ())) =
        values.map later
  | [] => rfl
  | value :: values => by
      change later value :: _ = _
      rw [pairWalk_after values]
      rfl

private theorem pairWalk_held (values : List α) (held : α) :
    values.foldr (pairStep index first second later) pairFinish (.inl held) =
      match values with
      | [] => [held]
      | next :: back => first held next :: second held next :: back.map later := by
  cases values with
  | nil => rfl
  | cons next back =>
      change first held next :: second held next :: _ = _
      rw [pairWalk_after]

private theorem pairWalk_before :
    ∀ (values : List α) (position : Nat),
      position ≤ index →
        values.foldr (pairStep index first second later) pairFinish (.inr (.inr position)) =
          pairAt (index - position) first second later values
  | [], _, _ => (pairAt_nil _ _ _ _).symm
  | value :: values, position, below => by
      change (match Nat.beq position index with
        | true => _
        | false => _) = _
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        change values.foldr (pairStep index first second later) pairFinish (.inl value) = _
        rw [pairWalk_held]
        cases values <;> rfl
      · rw [natBeq_of_ne reached, show index - position = (index - Nat.succ position) + 1 by omega,
          pairAt_cons]
        exact congrArg (List.cons value) (pairWalk_before values (Nat.succ position) (by omega))

theorem pairWalk (values : List α) :
    values.foldr (pairStep index first second later) pairFinish (.inr (.inr 0)) =
      pairAt index first second later values :=
  pairWalk_before index first second later values 0 (Nat.zero_le _)

end Pair

/-! ### Reading a fold of continuations -/

/-- A right fold of continuations read through `read` is the fold of the read
steps over the read entries. -/
theorem foldr_read {β γ σ L M : Type} (element : β → γ) (read : L → M) (step : β → (σ → L) → σ → L)
    (step' : γ → (σ → M) → σ → M) (finish : σ → L) (finish' : σ → M)
    (stepped : ∀ value rest state,
      read (step value rest state) = step' (element value) (fun state => read (rest state)) state)
    (finished : ∀ state, read (finish state) = finish' state) :
    ∀ (values : List β) (state : σ),
      read (values.foldr step finish state) = (values.map element).foldr step' finish' state
  | [], state => finished state
  | value :: values, state => by
      rw [List.foldr_cons, stepped, List.map_cons, List.foldr_cons]
      exact congrArg (fun rest => step' (element value) rest state)
        (funext fun state =>
          foldr_read element read step step' finish finish' stepped finished values state)

/-! ### The pair fold as Church code -/

section PairCode

variable {c : Ctx}

ch def pairAtTogetherFn over c {α : Ty} ⊢
    (α → α → α × α) → (α → α) → ℕ → List α → List α :=
  fun together later index values =>
    (foldr
      (fun value rest state =>
        match state with
        | inl held =>
            let outputs := together held value
            outputs.1 :: outputs.2 :: rest (inr (inl ()))
        | inr restState =>
            match restState with
            | inl _ => later value :: rest state
            | inr position =>
                match (if position == index then inl () else inr () : Unit ⊕ Unit) with
                | inl _ => rest (inl value)
                | inr _ => value :: rest (inr (inr (position + 1))))
      (fun state =>
        match state with
        | inl held => [held]
        | inr _ => [])
      values : α ⊕ (Unit ⊕ ℕ) → List α) (inr (inr 0))

ch def pairAtFn over c {α : Ty} ⊢
    (α → α → α) → (α → α → α) → (α → α) → ℕ → List α → List α :=
  fun first second =>
    pairAtTogetherFn (fun held next => (first held next, second held next))

theorem pairAtTogetherFn_eval {α : Ty} (total : α.total = true)
    (pure : Pure (pairAtTogetherFn (c := c) (α := α))) (env : Env base c)
    (together : α.denote base → α.denote base → α.denote base × α.denote base)
    (later : α.denote base → α.denote base) (index : Nat) (values : (Ty.list α).denote base) :
    denoteDecode base α
        ((pairAtTogetherFn (c := c) (α := α)).eval base pure env together later index values) =
      pairAt index (fun first second => (together first second).1)
        (fun first second => (together first second).2) later (denoteDecode base α values) := by
  revert pure
  unfold pairAtTogetherFn
  intro pure
  let first := fun first second => (together first second).1
  let second := fun first second => (together first second).2
  have _ := total
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right
    (Pure.right
      (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, LiteralForm.denote]
  refine Eq.trans ?_ (pairWalk index first second later _)
  refine (foldr_read id (denoteDecode base α) _ _ _ _ ?_ ?_ _ _).trans (congrArg
    (fun list =>
      List.foldr (pairStep index first second later) pairFinish list
        (.inr (.inr (0 : Nat)) : α.denote base ⊕ (Unit ⊕ Nat)))
    (List.map_id _))
  · intro value rest state
    rcases state with held | (⟨⟩ | position)
    · simp only [pairStep, denoteDecode_encode, id, first, second]
    · simp only [pairStep, denoteDecode_encode, id]
    · simp only [pairStep, id]
      cases Nat.beq position index <;> simp only [denoteDecode_encode]
  · intro state
    rcases state with held | _ <;> simp only [pairFinish, denoteDecode_encode]

end PairCode

/-! ### Moves as pair actions -/

section Facts

open Probability.Analysis.Gaussian (swapAt reverseFirst reverseSecond)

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
ch def entryAtFn over c ⊢ ℕ → List ℝ → ℝ :=
  fun index values =>
    (foldr
      (fun value rest position =>
        match (if position == index then inl () else inr () : Unit ⊕ Unit) with
        | inl _ => value
        | inr _ => rest (position + 1))
      (fun position => 0)
      values : ℕ → ℝ) 0

/-- `values.take i`: the fold stops at position `i`. -/
ch def takeFn over c ⊢ ℕ → List ℝ → List ℝ :=
  fun index values =>
    (foldr
      (fun value rest position =>
        match (if position == index then inl () else inr () : Unit ⊕ Unit) with
        | inl _ => []
        | inr _ => value :: rest (position + 1))
      (fun position => [])
      values : ℕ → List ℝ) 0

private theorem entryWalk (index : Nat) :
    ∀ (values : List Carrier) (position : Nat),
      position ≤ index →
        values.foldr (fun value rest position =>
              match Nat.beq position index with
              | true => value
              | false => rest (Nat.succ position)) (fun _ => zero) position =
          Probability.Analysis.Gaussian.entry values (index - position)
  | [], _, _ => by simp [Probability.Analysis.Gaussian.entry]
  | value :: values, position, below => by
      simp only [List.foldr_cons]
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        rfl
      · rw [natBeq_of_ne reached, entryWalk index values (Nat.succ position)
            (by omega), show index - position = (index - Nat.succ position) + 1 by omega]
        simp [Probability.Analysis.Gaussian.entry]

private theorem takeWalk (index : Nat) :
    ∀ (values : List Carrier) (position : Nat),
      position ≤ index →
        values.foldr (fun value rest position =>
              match Nat.beq position index with
              | true => []
              | false => value :: rest (Nat.succ position)) (fun _ => []) position =
          values.take (index - position)
  | [], _, _ => by simp
  | value :: values, position, below => by
      simp only [List.foldr_cons]
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        rfl
      · rw [natBeq_of_ne reached, takeWalk index values (Nat.succ position)
            (by omega), show index - position = (index - Nat.succ position) + 1 by omega]
        rfl

theorem entryAtFn_eval (pure : Pure (entryAtFn (c := c))) (env : Env base c) (index : Nat)
    (values : (Ty.list (.real .all)).denote base) :
    ((entryAtFn (c := c)).eval base pure env index values).val =
      Probability.Analysis.Gaussian.entry (reals values) index := by
  revert pure
  unfold entryAtFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval]
  refine (foldr_read Subtype.val Subtype.val _ _ _ _ ?_ ?_ _ (0 : Nat)).trans
    (entryWalk index _ 0 (Nat.zero_le _))
  · intro value rest position
    cases Nat.beq position index <;> rfl
  · intro position
    exact rat_zero

theorem takeFn_eval (pure : Pure (takeFn (c := c))) (env : Env base c) (index : Nat)
    (values : (Ty.list (.real .all)).denote base) :
    reals ((takeFn (c := c)).eval base pure env index values) = (reals values).take index := by
  revert pure
  unfold takeFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (foldr_read Subtype.val reals _ _ _ _ ?_ ?_ _ (0 : Nat)).trans
    (takeWalk index _ 0 (Nat.zero_le _))
  · intro value rest position
    cases Nat.beq position index <;>
      simp only [reals, denoteDecode_encode, List.map_cons, List.map_nil] <;>
      rfl
  · intro position
    simp only [reals, denoteDecode_encode, List.map_nil]

ch def takeEntryFn over c ⊢ ℕ → List ℝ → List ℝ × ℝ :=
  fun index values =>
    (foldr
      (fun value rest position =>
        match (if position == index then inl () else inr () : Unit ⊕ Unit) with
        | inl _ => ([], value)
        | inr _ =>
            let after := rest (position + 1)
            (value :: after.1, after.2))
      (fun position => ([], 0))
      values : ℕ → List ℝ × ℝ) 0

ch def combineWithFn over c ⊢ List ℝ → ℝ → List ℝ → List ℝ → List ℝ :=
  fun finish scalar left =>
    foldr
      (fun first rest right =>
        match listView right with
        | inl _ => finish
        | inr pair => (first + scalar * pair.1) :: rest pair.2)
      (fun right => finish)
      left

private theorem takeEntryWalk (index : Nat) :
    ∀ (values : List Carrier) (position : Nat),
      position ≤ index →
        values.foldr (fun value rest position =>
              match Nat.beq position index with
              | true => ([], value)
              | false =>
                  let after := rest (Nat.succ position)
                  (value :: after.1, after.2)) (fun _ => ([], zero)) position =
          (values.take (index - position), Probability.Analysis.Gaussian.entry values (index - position))
  | [], _, _ => by simp [Probability.Analysis.Gaussian.entry]
  | value :: values, position, below => by
      simp only [List.foldr_cons]
      by_cases reached : position = index
      · rw [natBeq_of_eq reached, reached, Nat.sub_self]
        rfl
      · rw [natBeq_of_ne reached, takeEntryWalk index values (Nat.succ position) (by omega),
          show index - position = (index - Nat.succ position) + 1 by omega]
        simp [Probability.Analysis.Gaussian.entry]

theorem takeEntryFn_eval (pure : Pure (takeEntryFn (c := c))) (env : Env base c) (index : Nat)
    (values : (Ty.list (.real .all)).denote base) :
    (reals ((takeEntryFn (c := c)).eval base pure env index values).1,
      ((takeEntryFn (c := c)).eval base pure env index values).2.val) =
      ((reals values).take index, Probability.Analysis.Gaussian.entry (reals values) index) := by
  revert pure
  unfold takeEntryFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (foldr_read Subtype.val
      (fun pair : (Ty.list (.real .all)).denote base × (Ty.real .all).denote base =>
        (reals pair.1, pair.2.val)) _ _ _ _ ?_ ?_ _ (0 : Nat)).trans
    (takeEntryWalk index _ 0 (Nat.zero_le _))
  · intro value rest position
    cases Nat.beq position index <;>
      simp only [reals, denoteDecode_encode, List.map_cons, List.map_nil] <;>
      rfl
  · intro position
    simp only [reals, denoteDecode_encode, List.map_nil]
    exact Prod.ext rfl rat_zero

theorem takeEntryFn_fst_eval (pure : Pure (takeEntryFn (c := c))) (env : Env base c) (index : Nat)
    (values : (Ty.list (.real .all)).denote base) :
    reals ((takeEntryFn (c := c)).eval base pure env index values).1 = (reals values).take index :=
  congrArg Prod.fst (takeEntryFn_eval pure env index values)

theorem takeEntryFn_snd_eval (pure : Pure (takeEntryFn (c := c))) (env : Env base c) (index : Nat)
    (values : (Ty.list (.real .all)).denote base) :
    ((takeEntryFn (c := c)).eval base pure env index values).2.val =
      Probability.Analysis.Gaussian.entry (reals values) index :=
  congrArg Prod.snd (takeEntryFn_eval pure env index values)

private theorem combineWithWalk
    (step : (Ty.real .all).denote base →
      ((Ty.list (.real .all)).denote base → (Ty.list (.real .all)).denote base) →
      (Ty.list (.real .all)).denote base → (Ty.list (.real .all)).denote base)
    (finish : (Ty.list (.real .all)).denote base → (Ty.list (.real .all)).denote base)
    (scalar : Carrier) (tail : List Carrier)
    (stepNil : ∀ first rest right, denoteDecode base (.real .all) right = [] →
      reals (step first rest right) = tail)
    (stepCons : ∀ first rest right second more,
      denoteDecode base (.real .all) right = second :: more →
        reals (step first rest right) =
          add first.val (mul scalar second.val) ::
            reals (rest (denoteEncode base (.real .all) more)))
    (finished : ∀ right, reals (finish right) = tail) :
    ∀ (lhs : List ((Ty.real .all).denote base)) (right : (Ty.list (.real .all)).denote base),
      reals (lhs.foldr step finish right) =
        Probability.Analysis.Gaussian.combine scalar (lhs.map Subtype.val) (reals right) ++ tail
  | [], right => by
      rw [List.foldr_nil, List.map_nil, Probability.Analysis.Gaussian.combine, List.zipWith_nil_left,
        List.nil_append]
      exact finished right
  | first :: lhs, right => by
      rw [List.foldr_cons, List.map_cons]
      cases rhs : denoteDecode base (.real .all) right with
      | nil =>
          have hR : reals right = [] := by unfold reals; rw [rhs]; rfl
          rw [hR, Probability.Analysis.Gaussian.combine, List.zipWith_nil_right, List.nil_append]
          exact stepNil first _ right rhs
      | cons second more =>
          have hR : reals right = second.val :: more.map Subtype.val := by
            unfold reals; rw [rhs]; rfl
          have hMore : reals (denoteEncode base (.real .all) more) = more.map Subtype.val := by
            unfold reals; rw [denoteDecode_encode]
          rw [stepCons first _ right second more rhs,
            combineWithWalk step finish scalar tail stepNil stepCons finished lhs
              (denoteEncode base (.real .all) more), hMore, hR]
          rfl

theorem combineWithFn_reals (pure : Pure (combineWithFn (c := c))) (env : Env base c)
    (finish : (Ty.list (.real .all)).denote base) (scalar : (Ty.real .all).denote base)
    (left right : (Ty.list (.real .all)).denote base) :
    reals ((combineWithFn (c := c)).eval base pure env finish scalar left right) =
      Probability.Analysis.Gaussian.combine scalar.val (reals left) (reals right) ++ reals finish := by
  revert pure
  unfold combineWithFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_viewValue,
    Surface.Derived.ListLaw.eval_consValue, BinaryOp.eval]
  refine combineWithWalk _ _ scalar.val (reals finish) ?_ ?_ ?_
    (denoteDecode base (.real .all) left) right
  · intro first rest right rhs
    simp only [rhs]
  · intro first rest right second more rhs
    simp only [rhs, reals, denoteDecode_encode, List.map_cons]
    rfl
  · intro right
    rfl

end Position

/-! ### Reversing two rows -/

section Rows

variable {c : Ctx}

/-- Probability's `reverseFirst` at a bound slope: the old node `i + 1` regressed
on the nodes before `i`. Its variance `q + c² p` is positive at positive
variances, so the fallback is never read. -/
ch def firstRowAt over c (index : ℕ) (first : Network.RowTy) (second : Network.RowTy) (slope : ℝ) ⊢ Network.RowTy :=
  (second.1 + slope * first.1,
    combineFn slope (takeFn index second.2.1) first.2.1,
    match toPositive? (toReal second.2.2 + slope * slope * toReal first.2.2) with
    | inl failed => 1
    | inr variance => variance)

/-- Probability's `reverseSecond` at a bound reversed row and gain `p c / s`: the
old node `i` regressed on the nodes before `i` and on the old node `i + 1`. -/
ch def secondRowAt over c (index : ℕ) (first : Network.RowTy) (second : Network.RowTy) (slope : ℝ)
    (reversed : Network.RowTy) (gain : ℝ) ⊢ Network.RowTy :=
  (first.1 - gain * reversed.1,
    snocFn (combineFn (-gain) first.2.1 reversed.2.1) gain,
    first.2.2 * second.2.2 / reversed.2.2)

ch def firstRowSplit over c (first : Network.RowTy) (second : Network.RowTy)
    (combine : List ℝ → ℝ → List ℝ → List ℝ → List ℝ) (split : List ℝ × ℝ) (slope : ℝ) ⊢
    Network.RowTy :=
  (second.1 + slope * first.1,
    combine [] slope split.1 first.2.1,
    match toPositive? (toReal second.2.2 + slope * slope * toReal first.2.2) with
    | inl failed => 1
    | inr variance => variance)

ch def secondRowSplit over c (first : Network.RowTy) (second : Network.RowTy)
    (combine : List ℝ → ℝ → List ℝ → List ℝ → List ℝ) (split : List ℝ × ℝ) (slope : ℝ)
    (reversed : Network.RowTy) (gain : ℝ) ⊢ Network.RowTy :=
  (first.1 - gain * reversed.1,
    combine [gain] (-gain) first.2.1 reversed.2.1,
    first.2.2 * second.2.2 / reversed.2.2)

ch def firstRowFromSplit over c (first : Network.RowTy) (second : Network.RowTy)
    (split : List ℝ × ℝ) (slope : ℝ) ⊢ Network.RowTy :=
  (second.1 + slope * first.1,
    combineFn slope split.1 first.2.1,
    match toPositive? (toReal second.2.2 + slope * slope * toReal first.2.2) with
    | inl failed => 1
    | inr variance => variance)

ch def reversePairFn over c ⊢ ℕ → Network.RowTy → Network.RowTy → Network.RowTy × Network.RowTy :=
  fun index first second =>
    let combine := combineWithFn
    let split := takeEntryFn index second.2.1
    let slope := split.2
    let reversed := firstRowSplit
    let gain := toReal first.2.2 * slope / reversed.2.2
    (reversed, secondRowSplit)

/-- The first row alone, without the second's preparation. -/
ch def reverseFirstFn over c ⊢ ℕ → Network.RowTy → Network.RowTy → Network.RowTy :=
  fun index first second =>
    let split := takeEntryFn index second.2.1
    let slope := split.2
    firstRowFromSplit

/-- The second row, with its slope, reversed row and gain bound once. -/
ch def reverseSecondFn over c ⊢ ℕ → Network.RowTy → Network.RowTy → Network.RowTy :=
  fun index first second =>
    let slope := entryAtFn index second.2.1
    let reversed := firstRowAt
    let gain := toReal first.2.2 * slope / reversed.2.2
    secondRowAt

/-- A later row reads the two reversed nodes in swapped columns. -/
ch def swapColumnsFn over c ⊢ ℕ → Network.RowTy → Network.RowTy :=
  fun index row =>
    (row.1,
      (foldr
        (fun value rest state =>
          match state with
          | inl held => value :: held :: rest (inr (inl ()))
          | inr restState =>
              match restState with
              | inl _ => value :: rest state
              | inr position =>
                  match (if position == index then inl () else inr () : Unit ⊕ Unit) with
                  | inl _ => rest (inl value)
                  | inr _ => value :: rest (inr (inr (position + 1))))
        (fun state =>
          match state with
          | inl held => [held]
          | inr _ => [])
        row.2.1 : ℝ ⊕ (Unit ⊕ ℕ) → List ℝ) (inr (inr 0)),
      row.2.2)

/-- Applies Bayes' rule locally to swap the ordering of two adjacent variables
`i` and `i + 1` in a linear-Gaussian belief network while preserving the exact
joint Gaussian distribution (an *arc reversal* step).

Rewrites rows `i` and `i + 1` using exact Gaussian regression formulas and
swaps columns `i` and `i + 1` in every subsequent row (Probability's
`reverseRows`). -/
ch def reverseAtFn over c ⊢ ℕ → List Network.RowTy → List Network.RowTy :=
  fun index rows =>
    pairAtTogetherFn (reversePairFn index) (swapColumnsFn index) index rows

open Probability.Analysis.Gaussian (reverseFirst reverseSecond pairSlope pairVariance pairGain
  pairVariance_positive swapAt)

/-- The value `firstRowAt` evaluates to: Probability's `reverseFirst`, with its
positive variance. -/
noncomputable def firstRowValue (index : Nat) (first second : Network.RowTy.denote base) :
    Network.RowTy.denote base :=
  (Carrier.Stock.Real.realLift (add second.1.val
      (mul (Probability.Analysis.Gaussian.entry (reals second.2.1) index) first.1.val)),
    realList (Probability.Analysis.Gaussian.combine
      (Probability.Analysis.Gaussian.entry (reals second.2.1) index) ((reals second.2.1).take index)
      (reals first.2.1)),
    ⟨pairVariance first.2.2.val second.2.2.val
        (Probability.Analysis.Gaussian.entry (reals second.2.1) index),
      pairVariance_positive first.2.2.property second.2.2.property _⟩)

/-- The value `secondRowAt` evaluates to: Probability's `reverseSecond`. -/
noncomputable def secondRowValue (index : Nat) (first second : Network.RowTy.denote base) :
    Network.RowTy.denote base :=
  let gain := div (mul first.2.2.val (Probability.Analysis.Gaussian.entry (reals second.2.1) index))
    (firstRowValue index first second).2.2.val
  (Carrier.Stock.Real.realLift
      (sub first.1.val (mul gain (firstRowValue index first second).1.val)),
    realList (Probability.Analysis.Gaussian.combine (neg gain) (reals first.2.1)
        (reals (firstRowValue index first second).2.1) ++ [gain]),
    ⟨div (mul first.2.2.val second.2.2.val) (firstRowValue index first second).2.2.val,
      Probability.Analysis.Gaussian.pairConditional_positive first.2.2.property second.2.2.property
        _⟩)

theorem toRow_firstRowValue (index : Nat) (first second : Network.RowTy.denote base) :
    NetworkLaw.toRow (firstRowValue index first second) =
      reverseFirst index (NetworkLaw.toRow first) (NetworkLaw.toRow second) := by
  unfold NetworkLaw.toRow firstRowValue
  rw [reals_realList]
  rfl

theorem toRow_secondRowValue (index : Nat) (first second : Network.RowTy.denote base) :
    NetworkLaw.toRow (secondRowValue index first second) =
      reverseSecond index (NetworkLaw.toRow first) (NetworkLaw.toRow second) := by
  unfold NetworkLaw.toRow secondRowValue firstRowValue
  rw [reals_realList, reals_realList]
  rfl

theorem firstRowAt_eval (pure : Pure (firstRowAt (c := c)))
    (env : Env base (.real .all :: Network.RowTy :: Network.RowTy :: .nat :: c))
    (slope : env.1.val = Probability.Analysis.Gaussian.entry (reals env.2.1.2.1) env.2.2.2.1) :
    (firstRowAt (c := c)).eval base pure env = firstRowValue env.2.2.2.1 env.2.2.1 env.2.1 := by
  revert pure
  unfold firstRowAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  have positive := pairVariance_positive env.2.2.1.2.2.property env.2.1.2.2.property
    (Probability.Analysis.Gaussian.entry (reals env.2.1.2.1) env.2.2.2.1)
  split
  · rename_i refused
    rw [slope] at refused
    cases (toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slope] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (classify_inr_val equal)
    subst readValue
    unfold firstRowValue
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
    · simp only [slope]
      rfl
    · dsimp only
      refine (realList_reals _).symm.trans (congrArg realList ?_)
      rw [combineFn_reals, takeFn_eval, slope]

theorem secondRowAt_eval (pure : Pure (secondRowAt (c := c)))
    (env : Env base
      (.real .all :: Network.RowTy :: .real .all :: Network.RowTy :: Network.RowTy :: .nat :: c))
    (slope : env.2.2.1.val =
      Probability.Analysis.Gaussian.entry (reals env.2.2.2.1.2.1) env.2.2.2.2.2.1)
    (reversed : env.2.1 = firstRowValue env.2.2.2.2.2.1 env.2.2.2.2.1 env.2.2.2.1)
    (gain : env.1.val = div (mul env.2.2.2.2.1.2.2.val env.2.2.1.val) env.2.1.2.2.val) :
    (secondRowAt (c := c)).eval base pure env =
      secondRowValue env.2.2.2.2.2.1 env.2.2.2.2.1 env.2.2.2.1 := by
  have gain : env.1.val =
      div
        (mul env.2.2.2.2.1.2.2.val
          (Probability.Analysis.Gaussian.entry (reals env.2.2.2.1.2.1) env.2.2.2.2.2.1))
        (firstRowValue env.2.2.2.2.2.1 env.2.2.2.2.1 env.2.2.2.1).2.2.val :=
    gain.trans (by rw [slope, reversed])
  revert pure
  unfold secondRowAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  unfold secondRowValue
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
  · dsimp only
    simp only [reversed, gain]
    rfl
  · dsimp only
    refine (realList_reals _).symm.trans (congrArg realList ?_)
    simp only [snocFn_reals, combineFn_reals, reversed, gain]
    rfl
  · simp only [reversed]
    rfl

private theorem firstRowSplit_eval (pure : Pure (firstRowSplit (c := c)))
    (env : Env base
      (.real .all :: .product (.list (.real .all)) (.real .all) ::
        .arrow (.list (.real .all)) (.arrow (.real .all) (.arrow (.list (.real .all))
          (.arrow (.list (.real .all)) (.list (.real .all))))) ::
        Network.RowTy :: Network.RowTy :: c))
    (index : Nat)
    (combineEq : ∀ finish scalar left right,
      reals (env.2.2.1 finish scalar left right) =
        Probability.Analysis.Gaussian.combine scalar.val (reals left) (reals right) ++ reals finish)
    (taken : reals env.2.1.1 = (reals env.2.2.2.1.2.1).take index)
    (slope : env.1.val = Probability.Analysis.Gaussian.entry (reals env.2.2.2.1.2.1) index) :
    (firstRowSplit (c := c)).eval base pure env = firstRowValue index env.2.2.2.2.1 env.2.2.2.1 := by
  revert pure
  unfold firstRowSplit
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval, Surface.Derived.ListLaw.eval_nilValue]
  have positive := pairVariance_positive env.2.2.2.2.1.2.2.property env.2.2.2.1.2.2.property
    (Probability.Analysis.Gaussian.entry (reals env.2.2.2.1.2.1) index)
  split
  · rename_i refused
    rw [slope] at refused
    cases (toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slope] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (classify_inr_val equal)
    subst readValue
    unfold firstRowValue
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
    · simp only [slope]
      rfl
    · dsimp only
      refine (realList_reals _).symm.trans (congrArg realList ?_)
      rw [combineEq, taken, slope]
      simp only [reals, denoteDecode_encode, List.map_nil, List.append_nil]

private theorem secondRowSplit_eval (pure : Pure (secondRowSplit (c := c)))
    (env : Env base
      (.real .all :: Network.RowTy :: .real .all :: .product (.list (.real .all)) (.real .all) ::
        .arrow (.list (.real .all)) (.arrow (.real .all) (.arrow (.list (.real .all))
          (.arrow (.list (.real .all)) (.list (.real .all))))) ::
        Network.RowTy :: Network.RowTy :: c))
    (index : Nat)
    (combineEq : ∀ finish scalar left right,
      reals (env.2.2.2.2.1 finish scalar left right) =
        Probability.Analysis.Gaussian.combine scalar.val (reals left) (reals right) ++ reals finish)
    (slope : env.2.2.1.val = Probability.Analysis.Gaussian.entry (reals env.2.2.2.2.2.1.2.1) index)
    (reversed : env.2.1 = firstRowValue index env.2.2.2.2.2.2.1 env.2.2.2.2.2.1)
    (gain : env.1.val = div (mul env.2.2.2.2.2.2.1.2.2.val env.2.2.1.val) env.2.1.2.2.val) :
    (secondRowSplit (c := c)).eval base pure env =
      secondRowValue index env.2.2.2.2.2.2.1 env.2.2.2.2.2.1 := by
  have gainVal : env.1.val =
      div
        (mul env.2.2.2.2.2.2.1.2.2.val
          (Probability.Analysis.Gaussian.entry (reals env.2.2.2.2.2.1.2.1) index))
        (firstRowValue index env.2.2.2.2.2.2.1 env.2.2.2.2.2.1).2.2.val :=
    gain.trans (by rw [slope, reversed])
  revert pure
  unfold secondRowSplit
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval,
    Surface.Derived.ListLaw.eval_consValue, Surface.Derived.ListLaw.eval_nilValue]
  unfold secondRowValue
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
  · dsimp only
    simp only [reversed, gainVal]
    rfl
  · dsimp only
    refine (realList_reals _).symm.trans (congrArg realList ?_)
    rw [combineEq]
    simp only [reals, denoteDecode_encode, List.map_cons, List.map_nil, reversed, gainVal]
    rfl
  · simp only [reversed]
    rfl

private theorem firstRowFromSplit_eval (pure : Pure (firstRowFromSplit (c := c)))
    (env : Env base
      (.real .all :: .product (.list (.real .all)) (.real .all) :: Network.RowTy :: Network.RowTy :: c))
    (index : Nat)
    (taken : reals env.2.1.1 = (reals env.2.2.1.2.1).take index)
    (slope : env.1.val = Probability.Analysis.Gaussian.entry (reals env.2.2.1.2.1) index) :
    (firstRowFromSplit (c := c)).eval base pure env = firstRowValue index env.2.2.2.1 env.2.2.1 := by
  revert pure
  unfold firstRowFromSplit
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  have positive := pairVariance_positive env.2.2.2.1.2.2.property env.2.2.1.2.2.property
    (Probability.Analysis.Gaussian.entry (reals env.2.2.1.2.1) index)
  split
  · rename_i refused
    rw [slope] at refused
    cases (toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slope] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (classify_inr_val equal)
    subst readValue
    unfold firstRowValue
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
    · simp only [slope]
      rfl
    · dsimp only
      refine (realList_reals _).symm.trans (congrArg realList ?_)
      rw [combineFn_reals, taken, slope]

theorem reversePairFn_eval (pure : Pure (reversePairFn (c := c))) (env : Env base c) (index : Nat)
    (first second : Network.RowTy.denote base) :
    (reversePairFn (c := c)).eval base pure env index first second =
      (firstRowValue index first second, secondRowValue index first second) := by
  revert pure
  unfold reversePairFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  let comb := (combineWithFn (c := Network.RowTy :: Network.RowTy :: .nat :: c)).eval base rfl
    (second, first, index, env)
  let sp := (takeEntryFn (c := _ :: Network.RowTy :: Network.RowTy :: .nat :: c)).eval base rfl
    (comb, second, first, index, env) index second.2.1
  have hCombine : ∀ finish scalar left right,
      reals (comb finish scalar left right) =
      Probability.Analysis.Gaussian.combine scalar.val (reals left) (reals right) ++ reals finish :=
    fun finish scalar left right => combineWithFn_reals rfl _ finish scalar left right
  have hTaken : reals sp.1 = (reals second.2.1).take index :=
    takeEntryFn_fst_eval (c := _ :: Network.RowTy :: Network.RowTy :: .nat :: c) rfl
      (comb, second, first, index, env) index second.2.1
  have hSlope : sp.2.val = Probability.Analysis.Gaussian.entry (reals second.2.1) index :=
    takeEntryFn_snd_eval (c := _ :: Network.RowTy :: Network.RowTy :: .nat :: c) rfl
      (comb, second, first, index, env) index second.2.1
  have hRev := firstRowSplit_eval (c := .nat :: c) rfl
    (sp.2, sp, comb, second, first, index, env) index hCombine hTaken hSlope
  exact Prod.ext hRev (secondRowSplit_eval (c := .nat :: c) rfl _ index hCombine hSlope hRev rfl)

theorem reverseFirstFn_eval (pure : Pure (reverseFirstFn (c := c))) (env : Env base c) (index : Nat)
    (first second : Network.RowTy.denote base) :
    (reverseFirstFn (c := c)).eval base pure env index first second =
      firstRowValue index first second := by
  revert pure
  unfold reverseFirstFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  exact firstRowFromSplit_eval (c := .nat :: c) rfl _ index
    (takeEntryFn_fst_eval _ _ index second.2.1)
    (takeEntryFn_snd_eval _ _ index second.2.1)

theorem swapColumnsFn_eval (pure : Pure (swapColumnsFn (c := c))) (env : Env base c) (index : Nat)
    (row : Network.RowTy.denote base) :
    NetworkLaw.toRow ((swapColumnsFn (c := c)).eval base pure env index row) =
      Row.swapColumns index (NetworkLaw.toRow row) := by
  revert pure
  unfold swapColumnsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure)))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, LiteralForm.denote]
  simp only [NetworkLaw.toRow, Row.swapColumns, swapAt_pairAt]
  congr 1
  unfold reals
  refine Eq.trans (congrArg (List.map Subtype.val) ?_)
    (pairAt_map Subtype.val _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _)
  refine Eq.trans ?_ (pairWalk index (fun _ next => next) (fun held _ => held) id _)
  refine (foldr_read id (denoteDecode base (.real .all)) _ _ _ _ ?_ ?_ _ _).trans (congrArg
    (fun list =>
      List.foldr (pairStep index (fun _ next => next) (fun held _ => held) id) pairFinish list
        (.inr (.inr (0 : Nat)) : (Ty.real .all).denote base ⊕ (Unit ⊕ Nat)))
    (List.map_id _))
  · intro value rest state
    rcases state with held | (⟨⟩ | position)
    · simp only [pairStep, denoteDecode_encode, id]
    · simp only [pairStep, denoteDecode_encode, id]
    · simp only [pairStep, id]
      cases Nat.beq position index <;> simp only [denoteDecode_encode]
  · intro state
    rcases state with held | _ <;> simp only [pairFinish, denoteDecode_encode]

/-- At any rows, `reverseAtFn i` is Probability's `reverseRows i`. -/
@[trust_claim] theorem reverseAtFn_eval (pure : Pure (reverseAtFn (c := c))) (env : Env base c)
    (index : Nat) (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((reverseAtFn (c := c)).eval base pure env index rows)).map
        NetworkLaw.toRow =
      reverseRows index ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow) := by
  revert pure
  unfold reverseAtFn
  intro pure
  simp only [phrase_eval, Var.get, pairAtTogetherFn_eval (α := Network.RowTy) rfl]
  rw [reverseRows_pairAt]
  exact pairAt_map NetworkLaw.toRow index
    (fun held next =>
      (congrArg NetworkLaw.toRow (congrArg Prod.fst (reversePairFn_eval _ _ index held next))).trans
        (toRow_firstRowValue index held next))
    (fun held next =>
      (congrArg NetworkLaw.toRow (congrArg Prod.snd (reversePairFn_eval _ _ index held next))).trans
        (toRow_secondRowValue index held next))
    (fun row => swapColumnsFn_eval _ _ index row) (denoteDecode base Network.RowTy rows)

end Rows

/-! ### Dropping a node -/

section Drop

variable {c : Ctx}

/-- Marginalizes out (forgets) the final variable of a Gaussian belief network
by dropping the last row when nothing later depends on it.

Computes `values.dropLast` via a right fold, returning `[]` on an empty list. -/
ch def dropSinkFn over c {α : Ty} ⊢ List α → List α :=
  fun values =>
    match foldr
        (fun value after =>
          match after with
          | inl _ => inr []
          | inr kept => inr (value :: kept))
        (inl () : Unit ⊕ List α)
        values with
    | inl _ => []
    | inr kept => kept

/-- Analytically marginalizes out latent variable `i` from a linear-Gaussian
belief network while preserving the exact joint distribution over all remaining
variables.

Moves variable `i` to the end of the network through adjacent arc reversals
(`reverseAtFn`), then drops the resulting sink row (`dropSinkFn`). Rows with no
node `i` are unchanged (Probability's `Network.dropNode`). -/
ch def dropNodeFn over c ⊢ ℕ → List Network.RowTy → List Network.RowTy :=
  fun index rows =>
    let reverse := reverseAtFn
    (foldr
      (fun row rest state =>
        rest (state.1 + 1,
          (state.2.1 || state.1 == index),
          match (if state.2.1 || state.1 == index then inl () else inr () : Unit ⊕ Unit) with
          | inl _ => reverse state.1 state.2.2
          | inr _ => state.2.2))
      (fun state =>
        match (if state.2.1 then inl () else inr () : Unit ⊕ Unit) with
        | inl _ => dropSinkFn state.2.2
        | inr _ => state.2.2)
      rows : ℕ × 𝔹 × List Network.RowTy → List Network.RowTy) (0, false, rows)

/-- Probability's `dropNode` on rows: sink node `i`, then drop the last row. -/
noncomputable def dropNodeRows (index : Nat) (rows : List Row) : List Row :=
  if index < rows.length then
    ((sinkFromList index rows.length).foldl (fun current position => reverseRows position current)
      rows).dropLast
  else rows
where
  /-- Probability's `sinkFrom`. -/
  sinkFromList (index count : Nat) : List Nat := Probability.Analysis.Gaussian.sinkFrom index count

private theorem dropSinkFold {β L : Type} (encode : List β → L) (read : L → List β)
    (step : β → Unit ⊕ L → Unit ⊕ L)
    (atEmpty : ∀ value after, step value (.inl after) = .inr (encode []))
    (atRest : ∀ value rest, step value (.inr rest) = .inr (encode (value :: read rest)))
    (readEncode : ∀ values, read (encode values) = values) :
    ∀ values : List β,
      values.foldr step (.inl ()) =
        (match values with
        | [] => .inl ()
        | _ :: _ => .inr (encode values.dropLast))
  | [] => rfl
  | [value] => atEmpty value ()
  | value :: next :: rest => by
      rw [List.foldr_cons, dropSinkFold encode read step atEmpty atRest readEncode (next :: rest)]
      dsimp only
      rw [atRest, readEncode]
      rfl

@[trust_claim] theorem dropSinkFn_eval {α : Ty} (pure : Pure (dropSinkFn (c := c) (α := α)))
    (env : Env base c) (values : (Ty.list α).denote base) :
    denoteDecode base α ((dropSinkFn (c := c) (α := α)).eval base pure env values) =
      (denoteDecode base α values).dropLast := by
  revert pure
  unfold dropSinkFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  rw [dropSinkFold (denoteEncode base α) (denoteDecode base α) _
      (by intros; rfl) (by intros; rfl) (denoteDecode_encode base α) (denoteDecode base α values)]
  cases denoteDecode base α values with
  | nil => simp only [denoteDecode_encode, List.dropLast_nil]
  | cons value rest => simp only [denoteDecode_encode]

end Drop

/-! ### The drop walk -/

section DropWalk

/-- A right fold of continuations whose step ignores the entry is a count of
steps. -/
theorem continue_walk {β γ δ : Type} (body : β → (γ → δ) → γ → δ) (step : γ → γ) (finish : γ → δ)
    (stepped : ∀ value rest state, body value rest state = rest (step state)) :
    ∀ (values : List β) (state : γ),
      values.foldr body finish state = finish (values.foldl (fun state _ => step state) state)
  | [], _ => rfl
  | value :: values, state => by
      rw [List.foldr_cons, stepped, continue_walk body step finish stepped values (step state)]
      rfl

variable {ρ : Type} (index : Nat) (reverse : Nat → ρ → ρ)

/-- One step of the drop: from position `i` on, reverse the position with the
next. -/
def dropStep (state : Nat × Bool × ρ) : Nat × Bool × ρ :=
  (Nat.succ state.1, state.2.1 || Nat.beq state.1 index,
    cond (state.2.1 || Nat.beq state.1 index) (reverse state.1 state.2.2) state.2.2)

theorem dropWalk_started {β : Type} :
    ∀ (values : List β) (position : Nat) (current : ρ),
      values.foldl (fun state _ => dropStep index reverse state) (position, true, current) =
        (position + values.length, true,
          (List.range' position values.length).foldl (fun rows place => reverse place rows) current)
  | [], position, current => by simp
  | _ :: values, position, current => by
      rw [List.foldl_cons]
      change values.foldl _ (Nat.succ position, true, reverse position current) = _
      rw [dropWalk_started values (Nat.succ position) (reverse position current), List.length_cons,
        List.range'_succ, List.foldl_cons]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem dropWalk_before {β : Type} :
    ∀ (values : List β) (position : Nat) (current : ρ),
      position ≤ index →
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
          show index + (values.length + 1) - index = values.length + 1 by omega, List.range'_succ,
          List.foldl_cons]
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

open Probability.Analysis.Gaussian (rows_split reverseRows_split reverseRows_short sinkFrom)

theorem length_reverseRows (index : Nat) (rows : List Row) :
    (reverseRows index rows).length = rows.length := by
  by_cases long : index + 1 < rows.length
  · obtain ⟨front, first, second, back, split, counted⟩ := rows_split long
    simp only [split, reverseRows_split first second back counted, List.length_append,
      List.length_cons, List.length_map]
  · rw [reverseRows_short (by omega)]

theorem reverseFold_map (pure : Pure (reverseAtFn (c := c))) (env : Env base c) :
    ∀ (positions : List Nat) (rows : (Ty.list Network.RowTy).denote base),
      (denoteDecode base Network.RowTy
            (positions.foldl
              (fun current place => (reverseAtFn (c := c)).eval base pure env place current)
              rows)).map
          NetworkLaw.toRow =
        positions.foldl (fun current place => reverseRows place current)
          ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow)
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

/-- At any rows, `dropNodeFn i` is Probability's `dropNode i` on rows. -/
@[trust_claim] theorem dropNodeFn_eval (pure : Pure (dropNodeFn (c := c))) (env : Env base c)
    (index : Nat) (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((dropNodeFn (c := c)).eval base pure env index rows)).map
        NetworkLaw.toRow =
      dropNodeRows index ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow) := by
  revert pure
  unfold dropNodeFn
  intro pure
  have stateTotal : (Ty.product .bool (.list Network.RowTy)).total = true := rfl
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left
    (Pure.right (Pure.right (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, LiteralForm.denote]
  rw [continue_walk _
      (dropStep index
        ((reverseAtFn (c := .list Network.RowTy :: .nat :: c)).eval base
          (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure))))) (rows, index, env)))
      _ ?stepped]
  case stepped =>
    intro row rest state
    rcases state with ⟨position, started, current⟩
    rcases Bool.eq_false_or_eq_true (Nat.beq position index) with hit | hit <;>
      cases started <;>
      simp only [dropStep, hit, Bool.false_or, Bool.true_or, Bool.cond_true,
        Bool.cond_false]
  rw [dropWalk_before index _ _ 0 rows (Nat.zero_le _), Nat.zero_add]
  by_cases inside : index < (denoteDecode base Network.RowTy rows).length
  · rw [ite_eq_left inside]
    simp only [dropNodeRows, dropNodeRows.sinkFromList, List.length_map, inside, ite_true]
    rw [dropSinkFn_eval, List.map_dropLast]
    refine (congrArg List.dropLast
        (reverseFold_map (c := .list Network.RowTy :: .nat :: c) _ (rows, index, env) _ rows)).trans
      ?_
    have split : List.range' index ((denoteDecode base Network.RowTy rows).length - index) =
        Probability.Analysis.Gaussian.sinkFrom index
            (denoteDecode base Network.RowTy rows).length ++
          [(denoteDecode base Network.RowTy rows).length - 1] := by
      rw [show (denoteDecode base Network.RowTy rows).length - index =
          (denoteDecode base Network.RowTy rows).length - 1 - index + 1 by omega,
        List.range'_concat]
      simp only [Probability.Analysis.Gaussian.sinkFrom, Nat.one_mul]
      congr 2
      omega
    rw [split, List.foldl_append, List.foldl_cons, List.foldl_nil,
      reverseRows_short (by rw [length_reverseFold, List.length_map]; omega)]
  · rw [ite_eq_right inside]
    simp only [dropNodeRows, List.length_map, inside, ite_false]

end DropEval

section Marginal

variable {c : Ctx}

/-- Probability's `reverseAlong` on rows. -/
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

/-- Probability's `marginal` on rows. -/
@[trust_claim] theorem marginal_rows (keep : List Bool) (network : Network) :
    (network.marginal keep).rows =
      (Probability.Analysis.Gaussian.dropped keep).foldl
        (fun current index => dropNodeRows index current) network.rows := by
  unfold Network.marginal
  generalize Probability.Analysis.Gaussian.dropped keep = positions
  induction positions generalizing network with
  | nil => rfl
  | cons index positions induction =>
      rw [List.foldl_cons, List.foldl_cons, induction, dropNode_rows]

/-- The positions whose flag is clear, ascending. -/
ch def droppedFn over c ⊢ List 𝔹 → List ℕ :=
  fun keep =>
    (foldr
      (fun flag rest position =>
        match (if flag then inl () else inr () : Unit ⊕ Unit) with
        | inl _ => rest (position + 1)
        | inr _ => position :: rest (position + 1))
      (fun position => [])
      keep : ℕ → List ℕ) 0

private theorem droppedWalk :
    ∀ (keep : List Bool) (position : Nat),
      keep.foldr (fun flag rest position =>
            match flag with
            | true => rest (Nat.succ position)
            | false => position :: rest (Nat.succ position)) (fun _ => []) position =
        Probability.Analysis.Gaussian.droppedFrom keep position
  | [], _ => rfl
  | true :: keep, position => droppedWalk keep (Nat.succ position)
  | false :: keep, position => congrArg (position :: ·) (droppedWalk keep (Nat.succ position))

@[trust_claim] theorem droppedFn_eval (pure : Pure (droppedFn (c := c))) (env : Env base c)
    (keep : (Ty.list .bool).denote base) :
    denoteDecode base .nat ((droppedFn (c := c)).eval base pure env keep) =
      Probability.Analysis.Gaussian.droppedFrom (denoteDecode base .bool keep) 0 := by
  revert pure
  unfold droppedFn
  intro pure
  have parts :=
    (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left (Pure.right (Pure.right pure)))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  refine (foldr_read id (denoteDecode base .nat) _ _ _ _ ?_ ?_ _ (0 : Nat)).trans
    (by rw [List.map_id]; exact droppedWalk _ 0)
  · intro flag rest position
    cases flag <;> simp only [denoteDecode_encode, id] <;> rfl
  · intro position
    exact denoteDecode_encode base .nat []

/-- Computes the exact marginal Gaussian belief network over the subset of active
variables marked `true` in `keep`, analytically integrating out every variable
marked `false` (for example, forgetting past state-space positions outside the
current Kalman window).

Drops each cleared position from last to first via `dropNodeFn` (Probability's
`Network.marginal`). -/
ch def marginalFn over c ⊢ List 𝔹 → List Network.RowTy → List Network.RowTy :=
  fun keep rows =>
    foldr (fun place current => dropNodeFn place current) rows (droppedFn keep)

private theorem marginalWalk {L : Type} (drop : Nat → L → L) (read : L → List Row)
    (dropped : ∀ index current, read (drop index current) = dropNodeRows index (read current)) :
    ∀ (positions : List Nat) (rows : L),
      read (positions.foldr drop rows) =
        positions.reverse.foldl (fun current index => dropNodeRows index current) (read rows)
  | [], _ => rfl
  | index :: positions, rows => by
      rw [List.foldr_cons, dropped, marginalWalk drop read dropped positions rows,
        List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[trust_claim] theorem marginalFn_eval (pure : Pure (marginalFn (c := c))) (env : Env base c)
    (keep : (Ty.list .bool).denote base) (rows : (Ty.list Network.RowTy).denote base) :
    (denoteDecode base Network.RowTy ((marginalFn (c := c)).eval base pure env keep rows)).map
        NetworkLaw.toRow =
      (Probability.Analysis.Gaussian.dropped (denoteDecode base .bool keep)).foldl
        (fun current index => dropNodeRows index current)
        ((denoteDecode base Network.RowTy rows).map NetworkLaw.toRow) := by
  revert pure
  unfold marginalFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share]
  rw [droppedFn_eval]
  exact marginalWalk _
    (fun current => (denoteDecode base Network.RowTy current).map NetworkLaw.toRow)
    (fun index current => dropNodeFn_eval _ _ index current) _ rows

/-- At rows that read as a network, `marginalFn keep` reads as its marginal. -/
@[trust_claim] theorem marginalFn_network (pure : Pure (marginalFn (c := c))) (env : Env base c)
    (keep : (Ty.list .bool).denote base) (rows : (Ty.list Network.RowTy).denote base)
    (network : Network)
    (shaped : (denoteDecode base Network.RowTy rows).map NetworkLaw.toRow = network.rows) :
    (denoteDecode base Network.RowTy ((marginalFn (c := c)).eval base pure env keep rows)).map
        NetworkLaw.toRow = (network.marginal (denoteDecode base .bool keep)).rows := by
  rw [marginalFn_eval, marginal_rows, shaped]

end Marginal

end RePPL.Distributions.GaussianVector.Moves
