module

public import RePPL.Ch.Data.RadixMassView
public import RePPL.Ch.Meaning.Safe.ValueCalls
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.RadixMap.Mass

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open Probability Probability.QuasiBorel

variable {ctx : Ctx}


open RePPL.Ch.Syntax.Binding

variable {n a k : Nat} {t l r : Point}
variable {u v w : Row}

def stats (a : Nat) (u : Row) : Pair := ((occupied a u).length, mass (occupied a u))

private theorem stats_append (a : Nat) (u v : Row) :
    stats a (u ++ v) = add (stats a u) (stats (a + u.length) v) := by
  simp only [stats, mass, occupied_append, List.map_append, List.sum_append, List.length_append, add]

private theorem add_assoc (x y z : Pair) : add (add x y) z = add x (add y z) := by
  simp only [add, Nat.add_assoc]

noncomputable def includeFrame (f : (space Ancestor).Carrier) (p : Pair) : Pair :=
  bif f.1 then add p (total f.2.2) else p

noncomputable def lower (t : Point) (d k : Nat) : Pair :=
  (descendRev (route d 0 k) t []).2.foldr includeFrame (0, 0)

private theorem priorFrames (k : Nat) (h : Block n a t u) (stack : Stack) :
    (descendRev (route n 0 k) t stack).2.foldr includeFrame (0, 0) =
    add (stack.foldr includeFrame (0, 0)) (stats a (u.take (k % 2^n))) := by
  induction n generalizing t a u stack with
  | zero =>
    rw [route_zero, Nat.pow_zero, Nat.mod_one, List.take_zero]
    rfl
  | succ n ih =>
    obtain ⟨v, w, hl, hr, eq⟩ := h.split
    subst u
    rw [route_succ, Nat.zero_add, offset_succ, descendRev]
    have size := hl.length
    have bound := Nat.mod_lt k (Nat.two_pow_pos n)
    cases b : k.testBit n
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [List.take_append_of_le_length (by omega)]
      exact ih hl _
    · simp only [ite_true, childPoint, siblingPoint, Bool.cond_true]
      rw [ih hr, List.foldr_cons, List.take_append, List.take_of_length_le (l := v) (by omega),
        stats_append, size, Nat.add_sub_cancel_left]
      change add (add _ (total (leftPoint t))) _ = _
      rw [add_assoc, hl.summary]
      rfl

@[trust_claim] theorem Block.before (h : Block n a t u) (k : Nat) :
    lower t n k = stats a (u.take (k % 2^n)) := by
  rw [lower, priorFrames k h]
  simp only [List.foldr_nil, add, Nat.zero_add]

@[trust_claim] theorem preceding_apply (s : Stack) (x : (environment ctx).Carrier) :
    meaning preceding preceding_safe (FirstOrder.List.encode s, x) =
      s.foldr includeFrame (0, 0) := by
  unfold preceding
  erw [listFold_apply, var_apply, lookup_head, FirstOrder.List.decode_encode,
    pair_apply, literal_apply]
  · congr 1
    · funext f p
      erw [lam_apply, lam_apply, ite_apply, projectFirst_apply, bindVal,
        oneArg summary summary_safe, summary_apply, projectSecond_apply, projectSecond_apply,
        pair_apply, binary_apply, binary_apply, projectFirst_apply, projectFirst_apply,
        projectSecond_apply, projectSecond_apply]
      · repeat erw [var_apply]
        repeat erw [lookup_tail]
        repeat erw [lookup_head]
        rfl
      all_goals safe
    all_goals rfl
  all_goals safe

@[trust_claim, safe_rule] theorem before_safe {d : Nat} {tree : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hi : Safe i Measure.Set.univ) :
    Safe (before d tree i) Measure.Set.univ := by
  unfold before
  have ok := (RadixKey.wordEncoding_ready d 0).safe hi
  safe

@[trust_claim] theorem before_apply (d : Nat) {tree : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hi : Safe i Measure.Set.univ)
    (s : Safe (before d tree i) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ s x = lower (meaning tree ht x) d (meaning i hi x) := by
  unfold before at s
  have ok := RadixKey.wordEncoding_ready d 0
  have hs := descendVal_safe ht (ok.safe hi)
  erw [oneArg preceding preceding_safe (Safe.projectSecond hs), projectSecond_apply _ _ hs,
    descendVal_apply _ ht (ok.safe hi), ok.apply i hi, preceding_apply]
  rfl

abbrev Cursor := Point × Nat × Nat × Nat

def half (d : Nat) := (2^d - 1) / 2 + 1

private theorem half_succ (n : Nat) : half (n+1) = 2^n := by
  have := Nat.two_pow_pos n
  rw [half, Nat.pow_succ]
  omega

noncomputable def visit (c : Cursor) : Cursor :=
  let (t, a, span, i) := c
  let openLeft := span - (total (leftPoint t)).1
  if i < openLeft then (leftPoint t, a, span / 2, i)
  else (rightPoint t, a + span, span / 2, i - openLeft)

def answer (r : Option Nat) : Value :=
  match r with
  | some k => .inr k
  | none => .inl ()

noncomputable def vacancy (n : Nat) (t : Point) (a i : Nat) : Value :=
  if i + (total t).1 < 2^n then .inr (Nat.repeat visit n (t, a, half n, i)).2.1 else .inl ()

private theorem seek_inside (h : Block n a t u) (s i : Nat) (width : n ≠ 0 → s = half n)
    (hi : i < (holes a u).length) :
    some (Nat.repeat visit n (t, a, s, i)).2.1 = (holes a u)[i]? := by
  induction n generalizing a t u s i with
  | zero =>
    cases h with
    | empty =>
      have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      rfl
    | leaf => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    obtain ⟨v, w, hl, hr, eq⟩ := h.split
    subst u
    rw [holes_append, hl.length, List.length_append] at hi
    have next : n ≠ 0 → 2^n / 2 = half n := by
      cases n with
      | zero => intro h; contradiction
      | succ m => rw [half_succ, Nat.pow_succ]; omega
    have size := complement a v
    rw [hl.length] at size
    have openings : 2^n - (total (leftPoint t)).1 = (holes a v).length := by
      rw [hl.summary]
      omega
    rw [width (by omega), half_succ, repeat_next, visit, holes_append, hl.length]
    simp only [openings]
    by_cases hit : i < (holes a v).length
    · rw [ite_eq_left hit, List.getElem?_append_left hit]
      exact ih hl _ _ next hit
    · rw [ite_eq_right hit, List.getElem?_append_right (by omega)]
      exact ih hr _ _ next (by omega)

@[trust_claim] theorem Block.missing (h : Block n a t u) (i : Nat) :
    vacancy n t a i = answer (holes a u)[i]? := by
  have size := complement a u
  rw [h.length] at size
  unfold vacancy
  by_cases inside : i < (holes a u).length
  · erw [ite_eq_left (by rw [h.summary]; omega), ← seek_inside h (half n) i (fun _ => rfl) inside]
    rfl
  · erw [ite_eq_right (by rw [h.summary]; omega), List.getElem?_eq_none (by omega)]
    rfl

@[trust_claim] theorem search_apply (t : Point) (a s i : Nat) (x : (environment ctx).Carrier) :
    meaning search search_safe ((t, a, s, i), x) = visit (t, a, s, i) := by
  unfold search
  erw [bindVal, leftVal_apply _ (Safe.projectFirst (Safe.var _)), projectFirst_apply, var_apply,
    lookup_head, bindVal, binary_apply, projectFirst_apply, projectFirst_apply, oneArg summary summary_safe (Safe.var _),
    summary_apply, ite_apply, binary_apply, pair_apply, pair_apply, pair_apply, pair_apply, pair_apply,
    pair_apply, rightVal_apply _ (Safe.projectFirst (Safe.var _)), binary_apply, binary_apply,
    binary_apply, literal_apply]
  · repeat first | erw [projectFirst_apply] | erw [projectSecond_apply]
    repeat erw [var_apply]
    repeat erw [lookup_tail]
    repeat erw [lookup_head]
    change (bif decide (i < s - (total (leftPoint t)).1) then _ else _) = _
    erw [Bool.cond_decide]
    rfl
    all_goals safe
  all_goals safe

private theorem top_mask {α : Type} (xs : List α) :
    xs.foldr (fun _ (y : Nat) => 2*y+1) 0 = 2^xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have := Nat.two_pow_pos xs.length
    rw [List.foldr_cons, ih, List.length_cons, Nat.pow_succ]
    omega

private theorem div_pow {α : Type} (xs : List α) (k : Nat) :
    xs.foldr (fun _ (y : Nat) => y/2) k = k / 2^xs.length := by
  induction xs with
  | nil => simp
  | cons h xs ih => rw [List.foldr_cons, ih, List.length_cons, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem mul_pow {α : Type} (xs : List α) (k : Nat) :
    xs.foldr (fun _ (y : Nat) => 2*y) k = 2^xs.length * k := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    rw [List.foldr_cons, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]

@[trust_claim, safe_rule] theorem gap_safe {m : Nat} :
    Safe (gap (context := ctx) (n := m)) Measure.Set.univ := by
  unfold gap
  safe

private theorem gap_choice (n count i k : Nat) :
    (bif (bif decide (2^n - 1 < i) then true else decide (2^n - 1 - i < count))
     then Sum.inl () else Sum.inr k) =
      if i + count < 2^n then Sum.inr k else Sum.inl () := by
  have := Nat.two_pow_pos n
  rw [Bool.cond_decide]
  split
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [Bool.cond_decide]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]

@[trust_claim] theorem gap_apply (t : Point) (k i : Nat) {m : Nat}
    (xs : List (Shape.Index [m])) (x : (environment ctx).Carrier) :
    meaning gap gap_safe (FirstOrder.List.encode xs, i, k, t, x) =
      vacancy xs.length t (first xs.length k) i := by
  unfold gap
  erw [bindVal, fold_const (a := .index [m]) (b := .nat) (fun (y : Nat) => 2*y+1),
    literal_apply, var_apply, lookup_head, FirstOrder.List.decode_encode, top_mask,
    bindVal, fold_const (a := .index [m]) (b := .nat) (fun (y : Nat) => y/2),
    var_apply, var_apply, lookup_tail, lookup_tail, lookup_tail, lookup_tail, lookup_head, lookup_head,
    FirstOrder.List.decode_encode, div_pow, bindVal,
    fold_const (a := .index [m]) (b := .nat) (fun (y : Nat) => 2*y),
    var_apply, var_apply, lookup_tail, lookup_tail, lookup_head, lookup_head,
    FirstOrder.List.decode_encode, mul_pow, ite_apply, ite_apply, binary_apply, literal_apply,
    binary_apply, binary_apply, projectFirst_apply, oneArg summary summary_safe (Safe.var _),
    summary_apply, inl_apply _ _ Safe.unit, unit_apply, bindVal, pair_apply, pair_apply, pair_apply,
    binary_apply, binary_apply, literal_apply, literal_apply, inr_apply, projectFirst_apply,
    projectSecond_apply, fold_const (a := .index [m]) (b := Vacancy) visit]
  · repeat erw [var_apply]
    repeat erw [lookup_tail]
    repeat erw [lookup_head]
    erw [FirstOrder.List.decode_encode, fold_repeat]
    · exact gap_choice xs.length (total t).1 i (Nat.repeat visit xs.length (t, first xs.length k, half xs.length, i)).2.1
    all_goals safe
  all_goals try safe
  all_goals intro h y
  all_goals
    first
    | erw [oneArg search search_safe (Safe.var _), var_apply, lookup_head]
      exact search_apply _ _ _ _ _
    | repeat first | erw [binary_apply] | erw [literal_apply] | erw [var_apply] | erw [lookup_head]
  all_goals first | rfl | safe

@[trust_claim, safe_rule] theorem missing_safe {d : Nat} {tree : Val ctx Tree}
    {key i : Val ctx .nat} (ht : Safe tree Measure.Set.univ)
    (hk : Safe key Measure.Set.univ) (hi : Safe i Measure.Set.univ) :
    Safe (missing d tree key i) Measure.Set.univ := by
  unfold missing
  safe

@[trust_claim] theorem missing_apply (d : Nat) {tree : Val ctx Tree} {key i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hk : Safe key Measure.Set.univ)
    (hi : Safe i Measure.Set.univ) (s : Safe (missing d tree key i) Measure.Set.univ)
    (x : (environment ctx).Carrier) :
    meaning _ s x =
      vacancy d (meaning tree ht x) (first d (meaning key hk x)) (meaning i hi x) := by
  unfold missing at s
  have he : Operations.nullaryValue (.positions [d]) =
      FirstOrder.List.encode (element := .index [d]) (Shape.enumerate [d]) := rfl
  erw [fourArgs gap gap_safe ht hk hi (Safe.nullary _), nullary_apply, he, gap_apply,
    Shape.length_enumerate]
  have size : d.mul 1 = d := Nat.mul_one d
  simp only [List.foldr_cons, List.foldr_nil, size]

@[trust_claim] theorem Index.range {tree : Val ctx Tree} {key i : Val ctx .nat}
    {source : View.Relation .nat .nat}
    (ht : Safe tree Measure.Set.univ) (hk : Safe key Measure.Set.univ)
    (hi : Safe i Measure.Set.univ) (x : (environment ctx).Carrier)
    (h : Index (meaning tree ht x) source) (ok : Nat.lt (meaning key hk x) (2^64))
    {d : Nat} (within : d ≤ 64) :
    let k : Nat := meaning key hk x
    let j : Nat := meaning i hi x
    let a := first d k
    let row := region d tree key
    let hs := region_safe (d := d) ht hk
    ∃ u : Row, u.length = 2^d ∧
      (∀ q, first d q = a → q < 2^64 → u[q % 2^d]? = some (source q)) ∧
      total (meaning row hs x) = stats a u ∧
      meaning (before d row key) (before_safe hs hk) x = stats a (u.take (k % 2^d)) ∧
      meaning (select d row i) (select_safe hs hi) x = fromOption (choices (occupied a u))[j]? ∧
      meaning (missing d row key i) (missing_safe hs hk hi) x = answer (holes a u)[j]? := by
  obtain ⟨u, valid, reads⟩ := h.row _ d ok within
  refine ⟨u, valid.length, reads, ?_⟩
  erw [before_apply d (region_safe ht hk) hk, select_apply d (region_safe ht hk) hi,
    missing_apply d (region_safe ht hk) hk hi, region_apply d ht hk]
  exact ⟨valid.summary, valid.before _, valid.select _, valid.missing _⟩

end RePPL.Ch.Data.RadixMap.Mass
