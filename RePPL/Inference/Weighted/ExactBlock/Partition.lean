module

public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.Weighted.Request
public import RePPL.Distributions.Categorical.Runtime.Code
public import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Surface.Derived.ListLaw
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.ExactBlock.Partition

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

abbrev Run := ty% {width : ℕ, rate : ℕ}
abbrev Runs := ty% List Run
abbrev Cursor := ty% {start : ℕ, ticket : ℕ, winner : Option ℕ}

ch def total over context (runs : Runs) ⊢ ℕ :=
  foldr (fun (run : Run) (rest : ℕ) => run.width * run.rate + rest) 0 runs

ch def advance over context (run : Run) (s : Cursor) ⊢ Cursor :=
  match s.winner with
  | none =>
    let cost := run.width * run.rate
    if s.ticket < cost then {s with winner := some (s.start + s.ticket / run.rate)}
    else {start := s.start + run.width, ticket := s.ticket - cost, winner := none}
  | some _winner => s

def select {context : Ctx} : Val (.nat :: Runs :: context) (.sum .unit .nat) :=
  let initial : Val (.nat :: Runs :: context) Cursor :=
    ch% runs, ticket ⊢ {start := 0, ticket, winner := none}
  .projectSecond (.projectSecond (.listFold (.lam (.lam advance)) initial (.var (.tail .head))))

@[trust_claim, safe_rule] theorem select_safe {context : Ctx} :
    Meaning.Safe (select (context := context)) Probability.Measure.Set.univ :=
  Meaning.Safe.of_pure (by rfl) _

ch def draw (runs : Runs) ⊢ Prob (Option ℕ) := do
  let n := total runs
  if n == 0 then return none
  else
    let ticket ← Distributions.Categorical.Runtime.Code.uniformIndex (n - 1)
    return select runs ticket

ch def block (runs : Runs) ⊢ Measure (Option ℕ) := do
  let index ← draw runs
  score (toNNReal (toReal (total runs)))
  return index

ch def one over context (mass : ℕ) (start : ℕ) (span : ℕ) (rate : ℕ) (base : ℕ) ⊢ Runs :=
  [{width := mass - start - span, rate := base},
   {width := span, rate},
   {width := start, rate := base}]

ch def oneTotal over context (mass : ℕ) (span : ℕ) (rate : ℕ) (base : ℕ) ⊢ ℕ :=
  (mass - span) * base + span * rate

ch def oneSelect over context (mass : ℕ) (start : ℕ) (span : ℕ) (rate : ℕ) (base : ℕ)
    (ticket : ℕ) ⊢ Option ℕ :=
  if ticket < start * base then some (ticket / base)
  else
    let remaining := ticket - start * base
    if remaining < span * rate then some (start + remaining / rate)
    else if remaining - span * rate < (mass - start - span) * base then
      some (start + span + (remaining - span * rate) / base)
    else none

namespace Law

abbrev Run := Nat × Nat
abbrev Cursor := Nat × Nat × Option Nat

def dense (runs : List Run) : List Nat :=
  runs.flatMap fun run => List.replicate run.1 run.2

def total (runs : List Run) : Nat :=
  (runs.map fun run => run.1 * run.2).sum

def advance (s : Cursor) (run : Run) : Cursor :=
  match s.2.2 with
  | some _ => s
  | none =>
    if s.2.1 < run.1 * run.2 then (s.1, s.2.1, some (s.1 + s.2.1 / run.2))
    else (s.1 + run.1, s.2.1 - run.1 * run.2, none)

def select (runs : List Run) (ticket : Nat) : Option Nat :=
  (runs.foldl advance (0, ticket, none)).2.2

def scan : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, r => if r < w then some 0 else (scan ws (r - w)).map Nat.succ

@[trust_claim] theorem total_eq (runs : List Run) : total runs = (dense runs).sum := by
  induction runs with
  | nil => rfl
  | cons run runs ih =>
    simp only [total, dense, List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append,
      List.sum_replicate_nat] at *
    rw [ih]

private theorem repeated (tail : List Nat) (n rate ticket : Nat) :
    scan (List.replicate n rate ++ tail) ticket =
      if ticket < n * rate then some (ticket / rate)
      else (scan tail (ticket - n * rate)).map (n + ·) := by
  induction n generalizing ticket with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, Nat.succ_mul]
    by_cases first : ticket < rate
    · rw [ite_eq_left first, ite_eq_left (by omega), Nat.div_eq_of_lt first]
    rw [ite_eq_right first, ih]
    by_cases inside : ticket - rate < n * rate
    · have pos : 0 < rate := Nat.pos_of_ne_zero fun h => by simp [h] at inside
      rw [ite_eq_left inside, ite_eq_left (by omega), Nat.div_eq_sub_div pos (by omega : rate ≤ ticket)]
      rfl
    · rw [ite_eq_right inside, ite_eq_right (by omega), Nat.sub_sub, Nat.add_comm rate,
        Option.map_map]
      congr 1
      funext i
      simp [Nat.add_right_comm]

private theorem finished (runs : List Run) (base ticket winner : Nat) :
    (runs.foldl advance (base, ticket, some winner)).2.2 = some winner := by
  induction runs with
  | nil => rfl
  | cons run runs ih => exact ih

private theorem select_from (runs : List Run) (base ticket : Nat) :
    (runs.foldl advance (base, ticket, none)).2.2 = (scan (dense runs) ticket).map (base + ·) := by
  induction runs generalizing base ticket with
  | nil => rfl
  | cons run runs ih =>
    rw [List.foldl_cons, show dense (run :: runs) = List.replicate run.1 run.2 ++ dense runs from rfl,
      repeated]
    simp only [advance]
    split
    · exact finished runs base ticket _
    · rw [ih, Option.map_map]
      congr 1
      funext i
      exact Nat.add_assoc _ _ _

@[trust_claim] theorem select_eq (runs : List Run) (ticket : Nat) :
    select runs ticket = scan (dense runs) ticket := by
  simpa [select] using select_from runs 0 ticket

@[trust_claim] theorem scan_none (weights : List Nat) (ticket : Nat) :
    scan weights ticket = none ↔ weights.sum ≤ ticket := by
  induction weights generalizing ticket with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [scan, List.sum_cons]
    split
    · simp
      omega
    · rw [Option.map_eq_none_iff, ih]
      omega

@[trust_claim] theorem winner_interval (weights : List Nat) (ticket i rate : Nat)
    (atIndex : weights[i]? = some rate) :
    scan weights ticket = some i ↔
      (weights.take i).sum ≤ ticket ∧ ticket < (weights.take i).sum + rate := by
  induction weights generalizing ticket i with
  | nil => simp at atIndex
  | cons w ws ih =>
    rw [scan]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst w
      simp [Option.map_eq_some_iff]
    | succ i =>
      rw [List.getElem?_cons_succ] at atIndex
      rw [List.take_succ_cons, List.sum_cons]
      split
      · simp
        omega
      · simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right, ih _ _ atIndex]
        omega

@[trust_claim] theorem select_none (runs : List Run) (ticket : Nat) :
    select runs ticket = none ↔ total runs ≤ ticket := by
  rw [select_eq, total_eq, scan_none]

@[trust_claim] theorem select_interval (runs : List Run) (ticket i rate : Nat)
    (atIndex : (dense runs)[i]? = some rate) :
    select runs ticket = some i ↔
      ((dense runs).take i).sum ≤ ticket ∧ ticket < ((dense runs).take i).sum + rate := by
  rw [select_eq, winner_interval _ _ _ _ atIndex]

def one (mass start span rate base : Nat) : List Run :=
  [(start, base), (span, rate), (mass - start - span, base)]

@[trust_claim] theorem one_total (mass start span rate base : Nat) (ok : start + span ≤ mass) :
    total (one mass start span rate base) = (mass - span) * base + span * rate := by
  simp only [total, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [show mass - span = start + (mass - start - span) from by omega, Nat.add_mul]
  omega

@[trust_claim] theorem one_select (mass start span rate base ticket : Nat) (ok : start + span ≤ mass) :
    select (one mass start span rate base) ticket =
      if ticket < start * base then some (ticket / base)
      else if ticket - start * base < span * rate then some (start + (ticket - start * base) / rate)
      else if ticket < (mass - span) * base + span * rate then
        some (start + span + (ticket - start * base - span * rate) / base)
      else none := by
  have full := one_total mass start span rate base ok
  simp only [total, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at full
  by_cases first : ticket < start * base
  · simp [select, one, advance, first]
  by_cases second : ticket - start * base < span * rate
  · simp [select, one, advance, first, second]
  have tail : ticket - start * base - span * rate < (mass - start - span) * base ↔
      ticket < (mass - span) * base + span * rate := by omega
  simp [select, one, advance, first, second, tail]
  split <;> rfl

end Law

open RePPL.Ch.Surface.Derived.ListLaw
open RePPL.Ch.Meaning.Space.Types

@[macro_inline, trust_claim] def weighted {X : Core.Law.QSpace}
    (encode : Probability.QuasiBorel.Hom X (environment [Runs])) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode (.sum .unit .nat)) block := by
  refine Weighted.Law.bindAt ?_ (Weighted.Law.bindAt ?_ ?_)
  · refine Weighted.Unit.unitWeighted (Exact.Sampler.Law.selfAt _ _ ?_)
    safe
  · exact Weighted.Law.scoreAt (by safe)
  · refine Weighted.Unit.unitWeighted (Exact.Sampler.Law.selfAt _ _ ?_)
    safe

def encodeResult : Option Nat → Unit ⊕ Nat
  | none => .inl ()
  | some i => .inr i

def encodeCursor (s : Law.Cursor) : Nat × Nat × (Unit ⊕ Nat) :=
  (s.1, s.2.1, encodeResult s.2.2)

@[trust_claim] theorem oneTotal_eval (base : Base) (m w r b : Nat) :
    (oneTotal (context := [])).eval base (by rfl) (b, r, w, m, ()) =
      ((m - w) * b + w * r : Nat) := by
  simp only [oneTotal, phrase_eval, Var.get, BinaryOp.eval]
  try rfl

@[trust_claim] theorem advance_eval (base : Base) {context : Ctx} (input : Env base context)
    (s : Law.Cursor) (run : Law.Run) :
    (advance (context := context)).eval base (by rfl) (encodeCursor s, run, input) =
      encodeCursor (Law.advance s run) := by
  rcases s with ⟨start, ticket, _ | i⟩
  · simp only [advance, phrase_eval, Var.get, BinaryOp.eval, Ty.share,
      encodeCursor, encodeResult, Law.advance]
    by_cases h : ticket < run.1 * run.2
    · rw [ite_eq_left h, show Nat.blt ticket (Nat.mul run.1 run.2) = true from Nat.blt_eq.mpr h]
      rfl
    · rw [ite_eq_right h, show Nat.blt ticket (Nat.mul run.1 run.2) = false from
        Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)]
      rfl
  · simp only [advance, phrase_eval, Var.get, encodeCursor, encodeResult, Law.advance]

@[trust_claim] theorem total_eval (base : Base) (runs : List Law.Run)
    (h : Pure (total (context := [])) := by rfl) :
    (total (context := [])).eval base h (denoteEncode base Run runs.reverse, ()) =
      (Law.total runs : Nat) := by
  unfold total Val.listFold at h ⊢
  rw [eval_listFold]
  simp only [phrase_eval, Var.get, BinaryOp.eval, denoteDecode_encode]
  change runs.reverse.foldr (fun r acc => r.1 * r.2 + acc) 0 = _
  rw [Law.total, ← List.sum_reverse_nat, ← List.map_reverse, List.sum_eq_foldr, List.foldr_map]

private theorem fold_eval (base : Base) {context : Ctx} (input : Env base context)
    (runs : List Law.Run) (start : Law.Cursor) :
    runs.foldl (fun s r => (advance (context := context)).eval base (by rfl) (s, r, input))
      (encodeCursor start) = encodeCursor (runs.foldl Law.advance start) := by
  induction runs generalizing start with
  | nil => rfl
  | cons run rest ih =>
    rw [List.foldl_cons, advance_eval, List.foldl_cons]
    exact ih _

@[trust_claim] theorem select_eval (base : Base) (runs : List Law.Run) (ticket : Nat)
    (h : Pure (select (context := [])) := by rfl) :
    (select (context := [])).eval base h (ticket, denoteEncode base Run runs.reverse, ()) =
      encodeResult (Law.select runs ticket) := by
  unfold select at h ⊢
  simp only [phrase_eval]
  rw [eval_listFold]
  simp only [phrase_eval, Var.get, denoteDecode_encode, Ty.share]
  rw [List.foldr_reverse]
  exact congrArg (fun x : Nat × Nat × (Unit ⊕ Nat) => x.2.2)
    (fold_eval base (context := [.nat, Runs]) (ticket, denoteEncode base Run runs.reverse, ())
      runs (0, ticket, none))

@[trust_claim] theorem oneSelect_eval (base : Base) (m start span rate b r : Nat)
    (within : start + span ≤ m) :
    (oneSelect (context := [])).eval base (by rfl) (r, b, rate, span, start, m, ()) =
      encodeResult (Law.select (Law.one m start span rate b) r) := by
  rw [Law.one_select _ _ _ _ _ _ within]
  simp only [oneSelect, phrase_eval, Var.get, BinaryOp.eval, Ty.share]
  have full := Law.one_total m start span rate b within
  simp only [Law.total, Law.one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at full
  split <;> rename_i h
  · rw [ite_eq_left (show r < start * b from Nat.blt_eq.mp h)]
    rfl
  have left : ¬r < start * b := fun ht => Bool.noConfusion (h.symm.trans (Nat.blt_eq.mpr ht))
  rw [ite_eq_right left]
  split <;> rename_i g
  · rw [ite_eq_left (show r - start * b < span * rate from Nat.blt_eq.mp g)]
    rfl
  have mid : ¬r - start * b < span * rate :=
    fun ht => Bool.noConfusion (g.symm.trans (Nat.blt_eq.mpr ht))
  rw [ite_eq_right mid]
  split <;> rename_i e
  · have before : r - start * b - span * rate < (m - start - span) * b := Nat.blt_eq.mp e
    rw [ite_eq_left (by omega)]
    rfl
  · have after : ¬r - start * b - span * rate < (m - start - span) * b :=
      fun ht => Bool.noConfusion (e.symm.trans (Nat.blt_eq.mpr ht))
    rw [ite_eq_right (by omega)]
    rfl

end RePPL.Inference.Exact.Blocks.ExactBlock.Partition
