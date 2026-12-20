module

public import RePPL.Ch.Data.RadixMass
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


abbrev Point := (space Tree).Carrier
abbrev Path := List Bool
abbrev Value := (space (.sum .unit .nat)).Carrier
abbrev Pair := Nat × Nat
abbrev Cells := List Pair
abbrev Stack := List (space Ancestor).Carrier

noncomputable def total (t : Point) : Pair :=
  match herePoint t with
  | .inl _ => (0, 0)
  | .inr n => n.2

noncomputable def entry (t : Point) : (space (.sum .unit Entry)).Carrier :=
  match herePoint t with
  | .inl _ => .inl ()
  | .inr n => n.1

noncomputable def single (key : Nat) (w : Value) : Point :=
  match w with
  | .inl _ => emptyPoint Node
  | .inr weight =>
    branchPoint (τ := Node) (.inr (.inr (key, weight), (1 : Nat), weight)) (emptyPoint Node) (emptyPoint Node)

def add (x y : Pair) : Pair := (x.1 + y.1, x.2 + y.2)

noncomputable def combine (left right : Point) : Point :=
  let s := add (total left) (total right)
  if s.1 = 0 then emptyPoint Node else branchPoint (.inr (.inl (), s)) left right

noncomputable def put : Path → Point → Nat → Value → Point
  | [], _, k, w => single k w
  | false :: p, t, k, w => combine (put p (leftPoint t) k w) (rightPoint t)
  | true :: p, t, k, w => combine (leftPoint t) (put p (rightPoint t) k w)

noncomputable def atPath : Path → Point → Point
  | [], t => t
  | bit :: p, t => atPath p (childPoint bit t)

noncomputable def find (p : Path) (t : Point) : Value :=
  match entry (atPath p t) with
  | .inl _ => .inl ()
  | .inr e => .inr e.2

def mass (xs : Cells) := (xs.map Prod.snd).sum

inductive Represents : Nat → Point → Cells → Prop where
  | empty (n : Nat) : Represents n (emptyPoint Node) []
  | leaf (key weight : Nat) : Represents 0 (single key (.inr weight)) [(key, weight)]
  | join {n l r xs ys} : Represents n l xs → Represents n r ys →
      Represents (n+1) (combine l r) (xs ++ ys)

variable {n : Nat} {t l r : Point} {xs ys : Cells}

private theorem total_empty : total (emptyPoint Node) = (0, 0) := by
  rw [total, herePoint_empty]

private theorem total_single (k w : Nat) : total (single k (.inr w)) = (1, w) := by
  erw [single, total, herePoint, viewPoint_branch]

private theorem mass_append (xs ys : Cells) : mass (xs ++ ys) = mass xs + mass ys := by
  simp only [mass, List.map_append, List.sum_append]

@[trust_claim] theorem Represents.summary (h : Represents n t xs) :
    total t = (xs.length, mass xs) := by
  induction h with
  | empty => exact total_empty
  | leaf k w => simpa [mass] using total_single k w
  | @join _ l r xs ys _ _ hl hr =>
    simp only [combine, add, hl, hr, List.length_append, mass_append]
    split
    · rename_i zero
      have xnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      have ynil : ys = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs ys
      exact total_empty
    · erw [total, herePoint, viewPoint_branch]

@[trust_claim] theorem Represents.zero (h : Represents n t xs) (empty : (total t).1 = 0) :
    t = emptyPoint Node := by
  cases h with
  | empty => rfl
  | leaf k w => rw [total_single] at empty; contradiction
  | join l r =>
    rw [combine]
    split
    · rfl
    · rename_i nonzero
      rw [combine, ite_eq_right nonzero] at empty
      erw [total, herePoint, viewPoint_branch] at empty
      exact absurd empty nonzero

@[trust_claim] theorem Represents.children (hl : Represents n l xs) (hr : Represents n r ys) :
    leftPoint (combine l r) = l ∧ rightPoint (combine l r) = r := by
  simp only [combine]
  split
  · rename_i zero
    simp only [add] at zero
    rw [leftPoint_empty, rightPoint_empty, hl.zero (by omega), hr.zero (by omega)]
    exact ⟨rfl, rfl⟩
  · erw [leftPoint, rightPoint, viewPoint_branch]
    exact ⟨rfl, rfl⟩

@[trust_claim] theorem Represents.split (h : Represents (n+1) t xs) :
    ∃ ys zs, Represents n (leftPoint t) ys ∧ Represents n (rightPoint t) zs ∧ xs = ys ++ zs := by
  cases h with
  | empty =>
    rw [leftPoint_empty, rightPoint_empty]
    exact ⟨[], [], .empty n, .empty n, rfl⟩
  | @join _ _ _ ys zs hl hr =>
    rw [(hl.children hr).1, (hl.children hr).2]
    exact ⟨ys, zs, hl, hr, rfl⟩

@[trust_claim] theorem Represents.put (p : Path) (h : Represents p.length t xs) (k : Nat) (w : Value) :
    ∃ ys, Represents p.length (Mass.put p t k w) ys := by
  induction p generalizing xs t with
  | nil =>
    cases w with
    | inl => exact ⟨_, .empty 0⟩
    | inr v => exact ⟨_, .leaf k v⟩
  | cons b p ih =>
    obtain ⟨_, _, hl, hr, _⟩ := h.split
    cases b
    · obtain ⟨_, valid⟩ := ih hl
      exact ⟨_, .join valid hr⟩
    · obtain ⟨_, valid⟩ := ih hr
      exact ⟨_, .join hl valid⟩

@[trust_claim] theorem Represents.read_put (p q : Path) (h : Represents p.length t xs)
    (length : p.length = q.length) (k : Nat) (w : Value) :
    find q (Mass.put p t k w) = if q = p then w else find q t := by
  induction p generalizing q t xs with
  | nil =>
    have : q = [] := List.length_eq_zero_iff.mp length.symm
    subst q
    rw [ite_eq_left rfl]
    cases w with
    | inl u =>
      cases u
      simp only [Mass.put, find, atPath, entry, single, herePoint_empty]
      rfl
    | inr =>
      simp only [Mass.put, find, atPath, entry, single, herePoint]
      erw [viewPoint_branch]
  | cons b p ih =>
    cases q with
    | nil => simp at length
    | cons c q =>
      obtain ⟨_, _, hl, hr, _⟩ := h.split
      obtain ⟨_, pl⟩ := hl.put p k w
      obtain ⟨_, pr⟩ := hr.put p k w
      have sizes : p.length = q.length := by simpa using length
      cases b <;> cases c <;>
        simp only [find, Mass.put, atPath, childPoint, cond, (pl.children hr).1,
          (pl.children hr).2, (hl.children pr).1, (hl.children pr).2,
          List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false,
          false_and, ite_false]
      · exact ih q hl sizes
      · exact ih q hr sizes

@[trust_claim, safe_rule] theorem empty_safe :
    Safe (empty (context := ctx)) Measure.Set.univ := emptyVal_safe

@[trust_claim, safe_rule] theorem path_safe {k : Val ctx .nat} (ks : Safe k Measure.Set.univ) :
    Safe (path k) Measure.Set.univ :=
  (RadixKey.wordEncoding_ready 64 0).safe ks

@[trust_claim, safe_rule] theorem summary_safe :
    Safe (summary (context := ctx)) Measure.Set.univ := by
  unfold summary
  safe

@[trust_claim, safe_rule] theorem join_safe :
    Safe (join (context := ctx)) Measure.Set.univ := by
  unfold join
  safe

@[trust_claim, safe_rule] theorem leaf_safe :
    Safe (leaf (context := ctx)) Measure.Set.univ := by
  unfold leaf
  safe

@[trust_claim, safe_rule] theorem item_safe :
    Safe (item (context := ctx)) Measure.Set.univ := by
  unfold item
  safe

@[trust_claim, safe_rule] theorem get_safe :
    Safe (get (context := ctx)) Measure.Set.univ := by
  unfold get
  safe

@[trust_claim] theorem builder_valid : builder.Valid := by
  intro ctx f t hf ht
  change Safe (attach f t) Measure.Set.univ
  unfold attach
  safe

@[trust_claim, safe_rule] theorem rebuild_safe {t : Val ctx Tree}
    {frames : Val ctx (.list Ancestor)} (ht : Safe t Measure.Set.univ)
    (hs : Safe frames Measure.Set.univ) : Safe (rebuild t frames) Measure.Set.univ :=
  builder_valid.rebuild ht hs

@[trust_claim, safe_rule] theorem edit_safe :
    Safe (edit (context := ctx)) Measure.Set.univ := by
  unfold edit
  safe

@[trust_claim, safe_rule] theorem descend_safe :
    Safe (descend (context := ctx)) Measure.Set.univ := by
  unfold descend
  safe

@[trust_claim, safe_rule] theorem preceding_safe :
    Safe (preceding (context := ctx)) Measure.Set.univ := by
  unfold preceding
  safe

@[trust_claim, safe_rule] theorem search_safe :
    Safe (search (context := ctx)) Measure.Set.univ := by
  unfold search
  safe

@[trust_claim] theorem summary_apply (t : Point) (x : (environment ctx).Carrier) :
    meaning summary summary_safe (t, x) = total t := by
  unfold summary at *
  erw [valueSumCases_apply _ _ _ _ (hereVal_safe (Safe.var _))
    (Safe.pair (Safe.literal _ _) (Safe.literal _ _)) (Safe.projectSecond (Safe.var _)),
    Space.Operations.sumCases_apply, hereVal_apply _ (Safe.var _), var_apply, lookup_head, total]
  cases herePoint t with
  | inl =>
    dsimp only
    erw [pair_apply _ _ _ (Safe.literal _ _) (Safe.literal _ _), literal_apply]
    rfl
  | inr =>
    dsimp only
    erw [projectSecond_apply _ _ (Safe.var _), var_apply, lookup_head]

@[trust_claim] theorem item_apply (t : Point) (x : (environment ctx).Carrier) :
    meaning item item_safe (t, x) = entry t := by
  unfold item
  erw [valueSumCases_apply _ _ _ _ (hereVal_safe (Safe.var _))
    (Safe.inl Safe.unit) (Safe.projectFirst (Safe.var _)), Space.Operations.sumCases_apply,
    hereVal_apply _ (Safe.var _), var_apply, lookup_head, entry]
  cases herePoint t with
  | inl =>
    dsimp only
    erw [inl_apply _ _ Safe.unit, unit_apply]
  | inr =>
    dsimp only
    erw [projectFirst_apply _ _ (Safe.var _), var_apply, lookup_head]

@[trust_claim] theorem leaf_apply (k : Nat) (v : Value) (x : (environment ctx).Carrier) :
    meaning leaf leaf_safe (v, k, x) = single k v := by
  unfold leaf
  erw [valueSumCases_apply _ _ _ _ (Safe.var _) empty_safe,
    Space.Operations.sumCases_apply, var_apply, lookup_head]
  · cases v with
    | inl =>
      dsimp only
      exact emptyVal_apply _ _
    | inr w =>
      dsimp only
      erw [bindVal, branchVal_apply _ (Safe.inr (Safe.var _)) empty_safe empty_safe,
        emptyVal_apply, inr_apply _ _ (Safe.var _), var_apply, lookup_head, pair_apply,
        inr_apply, pair_apply, pair_apply, literal_apply, var_apply, var_apply,
        lookup_tail, lookup_tail, lookup_head, lookup_head]
      all_goals first | safe | rfl
  · safe

@[trust_claim] theorem join_apply (l r : Point) (x : (environment ctx).Carrier) :
    meaning join join_safe (r, l, x) = combine l r := by
  unfold join
  erw [bindVal, oneArg summary summary_safe (Safe.var _), summary_apply, var_apply,
    lookup_tail, lookup_head, bindVal, oneArg summary summary_safe (Safe.var _),
    summary_apply, var_apply, lookup_tail, lookup_head, bindVal, pair_apply, binary_apply,
    binary_apply, projectFirst_apply, projectFirst_apply, projectSecond_apply,
    projectSecond_apply, var_apply, var_apply, lookup_tail, lookup_head, lookup_head,
    ite_apply, binary_apply, projectFirst_apply, literal_apply, var_apply, lookup_head,
    emptyVal_apply, branchVal_apply, inr_apply, pair_apply, inl_apply, unit_apply,
    var_apply, var_apply, var_apply]
  · repeat erw [lookup_tail]
    repeat erw [lookup_head]
    let s := add (total l) (total r)
    change (bif Nat.beq s.1 0 then emptyPoint Node else
      branchPoint (τ := Node) (.inr (.inl (), s)) l r) = _
    unfold combine
    dsimp only
    cases h : Nat.beq s.1 0
    · rw [ite_eq_right (show (add (total l) (total r)).1 ≠ 0 from
        fun e => by change s.1 = 0 at e; rw [e] at h; contradiction)]
      rfl
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]
      rfl
  all_goals safe

noncomputable def branch (f : (space Ancestor).Carrier) (t : Point) : Point :=
  cond f.1 (combine f.2.2 t) (combine t f.2.2)

@[trust_claim] theorem attach_apply : builder.Denotes branch := by
  intro ctx f t s hs ht x
  change Safe (attach f t) Measure.Set.univ at s
  change meaning _ s x = _
  unfold attach at s ⊢
  erw [ite_apply _ _ _ s (Safe.projectFirst hs), projectFirst_apply _ _ hs,
    twoArgs join join_safe (Safe.projectSecond (Safe.projectSecond hs)) ht,
    twoArgs join join_safe ht (Safe.projectSecond (Safe.projectSecond hs)),
    join_apply, join_apply, projectSecond_apply _ _ (Safe.projectSecond hs),
    projectSecond_apply _ _ hs]
  all_goals first | rfl | safe

def bits (k : Nat) := (RadixKey.wordBits 64 0 k).reverse

@[trust_claim] theorem bits_length (k : Nat) : (bits k).length = 64 := by
  rw [bits, RadixKey.wordBits, List.length_reverse, List.length_map, Shape.length_enumerate]
  rfl

private theorem path_eq {k : Val ctx .nat} (hs : Safe k Measure.Set.univ)
    (x : (environment ctx).Carrier) :
    (FirstOrder.List.decode (meaning (path k) (path_safe hs) x)).reverse =
      bits (meaning k hs x) :=
  congrArg List.reverse ((RadixKey.wordEncoding_ready 64 0).apply k hs (path_safe hs) x)

private theorem reconstruct (p : Path) (tree : Point) (frames : Stack) (k : Nat) (v : Value) :
    (descendRev p tree frames).2.reverse.foldr branch (single k v) =
      frames.reverse.foldr branch (put p tree k v) := by
  induction p generalizing tree frames with
  | nil => rfl
  | cons b p ih =>
    rw [descendRev, ih, List.reverse_cons, List.foldr_append]
    cases b <;> rfl

@[trust_claim] theorem edit_apply (t : Point) (k : Nat) (v : Value)
    (x : (environment ctx).Carrier) :
    meaning edit edit_safe (v, k, t, x) = put (bits k) t k v := by
  unfold edit rebuild
  erw [attach_apply.rebuild builder_valid, twoArgs leaf leaf_safe (Safe.var _) (Safe.var _),
    leaf_apply, projectSecond_apply, descendVal_apply _ (Safe.var _) (path_safe (Safe.var _)),
    path_eq, var_apply, var_apply, var_apply, FirstOrder.List.decode_encode]
  · repeat erw [lookup_tail]
    repeat erw [lookup_head]
    exact reconstruct (bits k) t [] k v
  all_goals safe

@[trust_claim] theorem path_fold (bs : Path) (t : Point) :
    bs.foldr childPoint t = atPath bs.reverse t := by
  suffices ∀ p, atPath p (bs.foldr childPoint t) = atPath (bs.reverse ++ p) t from by
    simpa only [atPath, List.append_nil] using this []
  induction bs with
  | nil => intro; rfl
  | cons b bs ih =>
    intro p
    rw [List.foldr_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: p)

@[trust_claim] theorem get_apply (t : Point) (k : Nat) (x : (environment ctx).Carrier) :
    meaning get get_safe (k, t, x) = find (bits k) t := by
  unfold get
  erw [valueSumCases_apply _ _ _ _ _ (Safe.inl Safe.unit)
      (Safe.inr (Safe.projectSecond (Safe.var _))), Space.Operations.sumCases_apply,
    oneArg item item_safe (subtreeVal_safe (Safe.var _) (path_safe (Safe.var _))),
    item_apply, subtreeVal_apply _ (Safe.var _) (path_safe (Safe.var _)), path_fold, path_eq,
    var_apply, var_apply, lookup_tail, lookup_head, lookup_head, find]
  · cases entry (atPath (bits k) t) with
    | inl =>
      dsimp only
      erw [inl_apply _ _ Safe.unit, unit_apply]
    | inr =>
      dsimp only
      erw [inr_apply _ _ (Safe.projectSecond (Safe.var _)), projectSecond_apply _ _ (Safe.var _),
        var_apply, lookup_head]
  all_goals safe

abbrev Selection := (space (.sum .unit Entry)).Carrier

def choices (xs : Cells) : Cells :=
  xs.flatMap fun e => List.replicate e.2 e

def fromOption (v : Option Pair) : Selection :=
  match v with
  | none => .inl ()
  | some e => .inr e

private theorem choices_length (xs : Cells) : (choices xs).length = mass xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [choices, List.flatMap_cons, List.length_append, List.length_replicate,
      ← choices, ih]
    rfl

noncomputable def down (x : Point × Nat) : Point × Nat :=
  let w := (total (leftPoint x.1)).2
  if x.2 < w then (leftPoint x.1, x.2) else (rightPoint x.1, x.2 - w)

@[trust_claim] theorem repeat_next {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

@[trust_claim] theorem fold_repeat {α β : Type} (f : β → β) (xs : List α) (x : β) :
    xs.foldr (fun _ y => f y) x = Nat.repeat f xs.length x := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact congrArg f ih

noncomputable def ticket (n : Nat) (t : Point) (i : Nat) : Selection :=
  if i < (total t).2 then entry (Nat.repeat down n (t, i)).1 else .inl ()

private theorem good_ticket (h : Represents n t xs) (i : Nat) (inside : i < mass xs) :
    entry (Nat.repeat down n (t, i)).1 = fromOption (choices xs)[i]? := by
  induction n generalizing t xs i with
  | zero =>
    cases h with
    | empty => exact False.elim (Nat.not_lt_zero _ inside)
    | leaf k w =>
      have bound : i < w := by simpa [mass] using inside
      simp only [Nat.repeat, choices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.getElem?_replicate_of_lt bound, fromOption, entry, single, herePoint]
      erw [viewPoint_branch]
  | succ n ih =>
    obtain ⟨ys, zs, hl, hr, eq⟩ := h.split
    subst xs
    rw [mass_append] at inside
    simp only [repeat_next, down, hl.summary, choices, List.flatMap_append]
    by_cases hit : i < mass ys
    · rw [ite_eq_left hit, List.getElem?_append_left]
      · exact ih hl i hit
      · exact (choices_length ys).symm ▸ hit
    · rw [ite_eq_right hit, List.getElem?_append_right]
      · erw [choices_length ys]
        exact ih hr _ (by omega)
      · exact (choices_length ys).symm ▸ Nat.le_of_not_gt hit

@[trust_claim] theorem Represents.ticket (h : Represents n t xs) (i : Nat) :
    Mass.ticket n t i = fromOption (choices xs)[i]? := by
  simp only [Mass.ticket, h.summary]
  by_cases inside : i < mass xs
  · erw [ite_eq_left inside]
    exact good_ticket h i inside
  · erw [ite_eq_right inside, List.getElem?_eq_none (by rw [choices_length]; omega)]
    rfl

@[trust_claim] theorem descend_apply (t : Point) (i : Nat) (x : (environment ctx).Carrier) :
    meaning descend descend_safe ((t, i), x) = down (t, i) := by
  unfold descend
  erw [bindVal, leftVal_apply _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _), var_apply, lookup_head,
    bindVal, projectSecond_apply, oneArg summary summary_safe (Safe.var _),
    summary_apply, var_apply, lookup_head,
    ite_apply, binary_apply, projectSecond_apply, pair_apply, pair_apply,
    rightVal_apply _ (Safe.projectFirst (Safe.var _)), projectFirst_apply, binary_apply, projectSecond_apply]
  · repeat erw [var_apply]
    repeat erw [lookup_tail]
    repeat erw [lookup_head]
    change (bif decide (i < (total (leftPoint t)).2) then _ else _) = _
    simp only [down, Bool.cond_decide]
    rfl
  all_goals safe

@[trust_claim, safe_rule] theorem select_safe {d : Nat} {t : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe t Measure.Set.univ) (hi : Safe i Measure.Set.univ) :
    Safe (select d t i) Measure.Set.univ := by
  unfold select
  safe

@[trust_claim] theorem positions {d : Nat} (x : (environment ctx).Carrier)
    (s : Safe (Phrase.nullary (.positions [d]) (context := ctx)) Measure.Set.univ) :
    FirstOrder.List.decode (meaning _ s x) = Shape.enumerate [d] := by
  erw [nullary_apply]
  exact FirstOrder.List.decode_encode _

@[trust_claim] theorem select_apply (d : Nat) {tree : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hi : Safe i Measure.Set.univ)
    (s : Safe (select d tree i) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ s x = ticket d (meaning tree ht x) (meaning i hi x) := by
  unfold select at s
  erw [ite_apply, binary_apply _ _ _ _ hi, projectSecond_apply, oneArg summary summary_safe ht,
    summary_apply, inl_apply _ _ Safe.unit, unit_apply, oneArg item item_safe, item_apply,
    projectFirst_apply, fold_const (a := .index [d]) (b := .product Tree .nat) down,
    pair_apply _ _ _ ht hi, positions, fold_repeat, Shape.length_enumerate]
  · let n : Nat := meaning i hi x
    change (bif decide (n < (total (meaning tree ht x)).2) then _ else _) = _
    erw [Bool.cond_decide]
    have d1 : d.mul 1 = d := Nat.mul_one d
    simp only [ticket, List.foldr_cons, List.foldr_nil, d1]
    rfl
  all_goals try safe
  intro _ r
  erw [oneArg descend descend_safe (Safe.var _), var_apply, lookup_head]
  exact descend_apply _ _ _

end RePPL.Ch.Data.RadixMap.Mass
