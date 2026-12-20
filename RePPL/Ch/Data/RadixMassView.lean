module

public import RePPL.Ch.Data.RadixMassLaw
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

def route (width offset k : Nat) : Path :=
  (RadixKey.wordBits width offset k).reverse

def first (width k : Nat) := 2^width * (k / 2^width)

@[trust_claim] theorem route_succ (n s k : Nat) :
    route (n+1) s k = k.testBit (s+n) :: route n s k := by
  simp only [route, RadixKey.wordBits, Shape.enumerate, List.finRange_succ_last,
    List.flatMap_append, List.flatMap_map, List.flatMap_singleton, List.map_cons, List.map_nil,
    List.map_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_flatMap, Fin.val_castSucc, Fin.val_last]

@[trust_claim] theorem route_zero (s k : Nat) : route 0 s k = [] := rfl

@[trust_claim] theorem first_succ (n k : Nat) :
    first n k = first (n+1) k + (if k.testBit n then 2^n else 0) := by
  have h := congrArg (fun x => 2^n * x) (Nat.mod_add_div (k / 2^n) 2)
  have p : k / 2^n % 2 = 0 ∨ k / 2^n % 2 = 1 := by omega
  simp only [first, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [Nat.mul_add, ← Nat.mul_assoc] at h
  rcases p with zero | one
  · rw [zero, Nat.mul_zero, Nat.zero_add] at h
    rw [h, zero, ite_eq_right (by decide), Nat.add_zero]
  · rw [one, Nat.mul_one, Nat.add_comm] at h
    rw [one, ite_eq_left rfl, h]

@[trust_claim] theorem offset_succ (n k : Nat) :
    k % 2^(n+1) = (if k.testBit n then 2^n else 0) + k % 2^n := by
  have h : k % 2^n + first n k = k := Nat.mod_add_div k _
  have h' : k % 2^(n+1) + first (n+1) k = k := Nat.mod_add_div k _
  rw [first_succ] at h
  omega

@[trust_claim] theorem first_zero {k n : Nat} (h : k < 2^n) : first n k = 0 := by
  rw [first, Nat.div_eq_of_lt h, Nat.mul_zero]

abbrev Row := List (Unit ⊕ Nat)

def occupied : Nat → Row → Cells
  | _, [] => []
  | a, .inl _ :: xs => occupied (a+1) xs
  | a, .inr v :: xs => (a, v) :: occupied (a+1) xs

def holes : Nat → Row → List Nat
  | _, [] => []
  | a, .inl _ :: xs => a :: holes (a+1) xs
  | a, .inr _ :: xs => holes (a+1) xs

variable {u v w : Row}

@[trust_claim] theorem occupied_append (a : Nat) (u v : Row) :
    occupied a (u ++ v) = occupied a u ++ occupied (a+u.length) v := by
  induction u generalizing a with
  | nil => simp [occupied]
  | cons x r ih =>
    cases x <;> simp only [List.cons_append, List.length_cons, occupied, ih, Nat.add_assoc, Nat.add_comm 1]

@[trust_claim] theorem holes_append (a : Nat) (u v : Row) :
    holes a (u ++ v) = holes a u ++ holes (a+u.length) v := by
  induction u generalizing a with
  | nil => simp [holes]
  | cons x r ih =>
    cases x <;> simp only [List.cons_append, List.length_cons, holes, ih, Nat.add_assoc, Nat.add_comm 1]

@[trust_claim] theorem complement (a : Nat) (u : Row) :
    (occupied a u).length + (holes a u).length = u.length := by
  induction u generalizing a with
  | nil => rfl
  | cons x r ih =>
    have := ih (a+1)
    cases x <;> simp only [occupied, holes, List.length_cons] <;> omega

private theorem occupied_empty (n a : Nat) :
    occupied a (List.replicate n (.inl ())) = [] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (a+1)

inductive Block : Nat → Nat → Point → Row → Prop where
  | empty (n a : Nat) : Block n a (emptyPoint Node) (List.replicate (2^n) (.inl ()))
  | leaf (a w : Nat) : Block 0 a (single a (.inr w)) [.inr w]
  | join {n a : Nat} {l r : Point} {u v : Row} :
      Block n a l u → Block n (a + 2^n) r v → Block (n+1) a (combine l r) (u ++ v)

@[trust_claim] theorem Block.length (h : Block n a t u) : u.length = 2^n := by
  induction h with
  | empty => exact List.length_replicate
  | leaf => rfl
  | join _ _ hl hr => rw [List.length_append, hl, hr, Nat.pow_succ, Nat.mul_two]

@[trust_claim] theorem Block.rep (h : Block n a t u) :
    Represents n t (occupied a u) := by
  induction h with
  | empty => rw [occupied_empty]; exact .empty _
  | leaf => exact .leaf _ _
  | join l _ hl hr =>
    rw [occupied_append, l.length]
    exact .join hl hr

@[trust_claim] theorem Block.split (h : Block (n+1) a t u) :
    ∃ v w, Block n a (leftPoint t) v ∧ Block n (a+2^n) (rightPoint t) w ∧ u = v ++ w := by
  cases h with
  | empty =>
    rw [leftPoint_empty, rightPoint_empty]
    refine ⟨_, _, .empty _ _, .empty _ _, ?_⟩
    rw [List.replicate_append_replicate, Nat.pow_succ, Nat.mul_two]
  | join l r =>
    rw [(l.rep.children r.rep).1, (l.rep.children r.rep).2]
    exact ⟨_, _, l, r, rfl⟩

@[trust_claim] theorem Block.write (k : Nat) (h : Block n (first n k) t u) (x : Value) :
    ∃ v, Block n (first n k) (put (route n 0 k) t k x) v := by
  induction n generalizing t u with
  | zero =>
    have address : first 0 k = k := by simp [first]
    rw [route_zero, put, address]
    cases x with
    | inl => exact ⟨_, .empty _ _⟩
    | inr => exact ⟨_, .leaf _ _⟩
  | succ n ih =>
    obtain ⟨_, _, hl, hr, _⟩ := h.split
    rw [route_succ, Nat.zero_add]
    have atKey := first_succ n k
    cases b : k.testBit n
    · simp only [b, Bool.false_eq_true, ite_false, Nat.add_zero] at atKey
      rw [← atKey] at hl
      obtain ⟨_, good⟩ := ih hl
      rw [atKey] at good
      exact ⟨_, .join good hr⟩
    · simp only [b, ite_true] at atKey
      rw [← atKey] at hr
      obtain ⟨_, good⟩ := ih hr
      rw [atKey] at good
      exact ⟨_, .join hl good⟩

@[trust_claim] theorem Block.region (width offset k : Nat)
    (h : Block (offset+width) (first (offset+width) k) t u) :
    ∃ v, Block offset (first offset k) (atPath (route width offset k) t) v := by
  induction width generalizing u t with
  | zero => exact ⟨u, h⟩
  | succ w ih =>
    obtain ⟨_, _, hl, hr, _⟩ := h.split
    rw [route_succ, atPath]
    apply Exists.elim (show ∃ v,
        Block (offset+w) (first (offset+w) k) (childPoint (k.testBit (offset+w)) t) v from by
      rw [first_succ]
      cases b : k.testBit (offset+w)
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ⟨_, hl⟩
      · exact ⟨_, hr⟩)
    exact fun _ localTree => ih localTree

@[trust_claim] theorem Block.read (k : Nat) (h : Block n a t u) :
    some (find (route n 0 k) t) = u[k % 2^n]? := by
  induction n generalizing t a u with
  | zero =>
    rw [route_zero, Nat.pow_zero, Nat.mod_one]
    cases h with
    | empty => erw [find, atPath, entry, herePoint_empty]; rfl
    | leaf => erw [find, atPath, entry, single, herePoint, viewPoint_branch]; rfl
  | succ n ih =>
    obtain ⟨v, w, hl, hr, eq⟩ := h.split
    subst u
    rw [route_succ, Nat.zero_add, offset_succ]
    have sz := hl.length
    have bound := Nat.mod_lt k (Nat.two_pow_pos n)
    cases b : k.testBit n
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [List.getElem?_append_left (by omega)]
      exact ih hl
    · simp only [ite_true]
      rw [List.getElem?_append_right (by omega), sz, Nat.add_sub_cancel_left]
      exact ih hr

abbrev Change := View.Change .nat .nat

def applyChange {ctx : Ctx} : Val (Tree :: Change :: ctx) Tree :=
  ch% change, tree ⊢ edit tree change.1 change.2

def materialize (history : Val ctx (.list Change)) : Val ctx Tree :=
  ch% foldr (fun change tree => applyChange) empty history

def read (t : Val ctx Tree) (k : Val ctx .nat) : Val ctx (.sum .unit .nat) :=
  ch% get t k

@[trust_claim] theorem applyChange_safe :
    Safe (applyChange (ctx := ctx)) Measure.Set.univ := by
  unfold applyChange
  safe

@[trust_claim] theorem materialize_safe {history : Val ctx (.list Change)}
    (s : Safe history Measure.Set.univ) : Safe (materialize history) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam applyChange_safe)) empty_safe s

@[trust_claim] theorem read_safe {t : Val ctx Tree} {k : Val ctx .nat}
    (st : Safe t Measure.Set.univ) (sk : Safe k Measure.Set.univ) :
    Safe (read t k) Measure.Set.univ := by
  unfold read
  safe

structure Index (t : Point) (source : View.Relation .nat .nat) : Prop where
  valid : ∃ xs, Block 64 0 t xs
  lookup : ∀ q : Nat, q < 2 ^ 64 → find (bits q) t = source q

@[trust_claim] theorem Index.empty : Index (emptyPoint Node) (fun _ => .inl ()) where
  valid := ⟨_, .empty 64 0⟩
  lookup q _ := by
    unfold find
    have emptyPath (p : Path) : atPath p (emptyPoint Node) = emptyPoint Node := by
      induction p with
      | nil => rfl
      | cons b p ih => rw [atPath, childPoint_empty, ih]
    rw [emptyPath, entry, herePoint_empty]

@[trust_claim] theorem Index.write {source : View.Relation .nat .nat} (h : Index t source)
    (k : Nat) (v : Value) (ok : k < 2^64) :
    Index (put (bits k) t k v) (View.assign source k v) := by
  classical
  obtain ⟨xs, valid⟩ := h.valid
  have vt : Represents (bits k).length t (occupied 0 xs) := (bits_length k).symm ▸ valid.rep
  constructor
  · rw [← first_zero ok] at valid
    obtain ⟨ys, good⟩ := valid.write k v
    rw [first_zero ok] at good
    exact ⟨ys, good⟩
  · intro q hq
    rw [vt.read_put (bits k) (bits q) (by rw [bits_length, bits_length]), h.lookup q hq]
    unfold View.assign
    by_cases eq : (q : (space .nat).Carrier) = k
    · subst q
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have ne : bits q ≠ bits k := fun same => eq <|
        (RadixKey.wordEncoding_sound 64).injective q k hq ok (List.reverse_inj.mp same)
      rw [ite_eq_right ne, ite_eq_right eq]

@[trust_claim] theorem applyChange_apply (t : Point) (c : (space Change).Carrier)
    (x : (environment ctx).Carrier) :
    meaning applyChange applyChange_safe (t, c, x) = put (bits c.1) t c.1 c.2 := by
  unfold applyChange
  erw [threeArgs edit edit_safe (Safe.var _) (Safe.projectFirst (Safe.var _))
      (Safe.projectSecond (Safe.var _)), edit_apply, projectSecond_apply _ _ (Safe.var _),
    projectFirst_apply _ _ (Safe.var _), var_apply, var_apply, lookup_tail, lookup_head, lookup_head]

@[trust_claim] theorem materialize_index {history : Val ctx (.list Change)}
    (hs : Safe history Measure.Set.univ) (x : (environment ctx).Carrier)
    (within : ∀ c ∈ FirstOrder.List.decode (meaning history hs x), Nat.lt c.1 (2^64)) :
    Index (meaning (materialize history) (materialize_safe hs) x)
      (View.latest (FirstOrder.List.decode (meaning history hs x))) := by
  have step := applyChange_safe (ctx := ctx)
  unfold materialize
  erw [listFold_apply _ _ _ _ (Safe.lam (Safe.lam step)) empty_safe hs, emptyVal_apply]
  generalize FirstOrder.List.decode (meaning history hs x) = records at *
  induction records with
  | nil => exact Index.empty
  | cons c rest ih =>
    erw [List.foldr_cons, lam_apply _ (Safe.lam (Safe.lam step)) (Safe.lam step),
      lam_apply _ (Safe.lam step) step, applyChange_apply]
    exact (ih (fun y hy => within y (List.mem_cons_of_mem _ hy))).write c.1 c.2 (within c (by simp))

@[trust_claim] theorem indexed_scan (history : Val (.nat :: ctx) (.list Change))
    (hs : Safe history Measure.Set.univ) (q : Nat) (x : (environment ctx).Carrier)
    (ok : q < 2^64)
    (within : ∀ c ∈ FirstOrder.List.decode (meaning history hs (q, x)), Nat.lt c.1 (2^64)) :
    meaning (read (materialize history) (.var .head))
        (read_safe (materialize_safe hs) (Safe.var _)) (q, x) =
      meaning (View.scan history) (View.scan_safe hs) (q, x) := by
  unfold read
  erw [View.scan_latest, twoArgs get get_safe (materialize_safe hs) (Safe.var _),
    get_apply, var_apply, lookup_head]
  exact (materialize_index hs _ within).lookup q ok

private theorem same_route {k q n : Nat} (h : first n q = first n k) (w : Nat) :
    route w n q = route w n k := by
  have div : q / 2^n = k / 2^n := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) h
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [route_succ, route_succ, ih, Nat.add_comm n w, ← Nat.testBit_div_two_pow,
      ← Nat.testBit_div_two_pow, div]

private theorem route_split (w n k : Nat) :
    route (n+w) 0 k = route w n k ++ route n 0 k := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Nat.add_succ, route_succ, route_succ w, ih, Nat.zero_add, List.cons_append]

private theorem atPath_append (p q : Path) (t : Point) :
    atPath (p ++ q) t = atPath q (atPath p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih => exact ih (childPoint b t)

variable {source : View.Relation .nat .nat}

@[trust_claim] theorem Index.row (h : Index t source) (k n : Nat) (ok : k < 2^64) (size : n ≤ 64) :
    ∃ u, Block n (first n k) (atPath (route (64-n) n k) t) u ∧
      ∀ q, first n q = first n k → q < 2^64 → u[q % 2^n]? = some (source q) := by
  obtain ⟨xs, valid⟩ := h.valid
  have whole : Block (n + (64-n)) (first (n+(64-n)) k) t xs := by
    rw [Nat.add_sub_of_le size, first_zero ok]
    exact valid
  obtain ⟨u, hu⟩ := whole.region (64-n) n k
  refine ⟨u, hu, ?_⟩
  intro q same bound
  have path : bits q = route (64-n) n k ++ route n 0 q := by
    rw [← same_route same, ← route_split, Nat.add_sub_of_le size]
    rfl
  rw [← hu.read q, ← h.lookup q bound, path]
  unfold find
  rw [atPath_append]

@[trust_claim, safe_rule] theorem region_safe {d : Nat} {tree : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hi : Safe i Measure.Set.univ) :
    Safe (region d tree i) Measure.Set.univ :=
  subtreeVal_safe ht ((RadixKey.wordEncoding_ready _ _).safe hi)

@[trust_claim] theorem region_apply (d : Nat) {tree : Val ctx Tree} {i : Val ctx .nat}
    (ht : Safe tree Measure.Set.univ) (hi : Safe i Measure.Set.univ)
    (s : Safe (region d tree i) Measure.Set.univ) (x : (environment ctx).Carrier) :
    meaning _ s x = atPath (route (64-d) d (meaning i hi x)) (meaning tree ht x) := by
  unfold region at s
  have ok := RadixKey.wordEncoding_ready (64-d) d
  erw [subtreeVal_apply _ ht (ok.safe hi), ok.apply i hi, path_fold]
  rfl

@[trust_claim] theorem Block.summary (h : Block n a t u) :
    total t = ((occupied a u).length, mass (occupied a u)) :=
  h.rep.summary

@[trust_claim] theorem Block.select (h : Block n a t u) (i : Nat) :
    ticket n t i = fromOption (choices (occupied a u))[i]? :=
  h.rep.ticket i

end RePPL.Ch.Data.RadixMap.Mass
