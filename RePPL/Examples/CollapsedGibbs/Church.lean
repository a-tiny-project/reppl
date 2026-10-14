import RePPL.Examples.CollapsedGibbs.Step
import RePPL.Distributions.Categorical.Call

set_option autoImplicit false

/-! # The collapsed Gibbs site as Church code

The site at item `i` is Church code over the current labels (`site`): it
deletes the item and relabels the others in first-use order (`deleted`), draws
a lane with the categorical primitive from the item's weight at each slot
(`weights`), and re-seats the item at the drawn slot in first-use order
(`reseated`). A scan is the sites in item order, unrolled as binds
(`scanCode`).

Every list operation is a fold or a case on the list, read into the Lean
function it computes:

* `eraseAt` and `insertAt` remove and insert at a fixed position;
* `canonList` relabels in first-use order through PitmanYor's `labels` fold
  and an index fold, reading the index as a natural through `natOf`;
* `tensorOf` reads a list into the item tensor the mass takes as its
  assignment.

A slot's weight is its Pitman–Yor seat factor at rational `θ` and `d` times its
predictive, the mass Val at the slot with the item over the mass there with the
item at a label no other item uses (`n + 1`). The weights, at the others'
canonical partition, are the lane weights `lanes` of the scan in Step.lean, so
the site's law at a partition is its `siteMove` (`site_kernel`). The posterior lives on the partitions, so each
site's section keeps it (`agree_invariant`), and so does the scan's
(`scan_invariant`).
-/

namespace RePPL.Examples.CollapsedGibbs.Church

open RePPL.Ch RePPL.Ch.Semantics RePPL.Examples.PitmanYor
open Problib Problib.Real Problib.Real.Construction

variable {Δ : Ctx}

/-! ### List folds -/

/-- Bind a value beneath a body. -/
abbrev letIn {first ty : Ty} (value : Val Δ first) (body : Val (first :: Δ) ty) : Val Δ ty :=
  .app (.lam body) value

/-- A list's length, as a real. -/
def lengthReal (list : Val Δ (.list .nat)) : Val Δ .real :=
  .listFold (.lam (.lam (.realAdd (.var .head) (.real 1)))) (.real 0) list

/-- How many entries of a list equal a label, as a real. -/
def countReal (label : Var Δ .nat) (list : Val Δ (.list .nat)) : Val Δ .real :=
  .listFold (.lam (.lam (.ite (.natEq (.var (.tail .head)) (.var (.tail (.tail label))))
    (.realAdd (.var .head) (.real 1)) (.var .head)))) (.real 0) list

/-- A label's first position in a list, or the list's length, as a real. -/
def indexReal (label : Var Δ .nat) (list : Val Δ (.list .nat)) : Val Δ .real :=
  .listFold (.lam (.lam (.ite (.natEq (.var (.tail .head)) (.var (.tail (.tail label))))
    (.real 0) (.realAdd (.var .head) (.real 1))))) (.real 0) list

/-- The natural a real names, for the naturals up to `bound`. -/
def natOf : Nat → Var Δ .real → Val Δ .nat
  | 0, _ => .nat 0
  | bound + 1, value =>
      .ite (.realLt (.real ((bound : Rat) + 1 / 2)) (.var value)) (.nat (bound + 1)) (natOf bound value)

/-- A list without its entry at a position. -/
def eraseAt : {Δ : Ctx} → Nat → Val Δ (.list .nat) → Val Δ (.list .nat)
  | _, 0, list => .valueSumCases (.listView list) .listNil (.projectSecond (.var .head))
  | _, position + 1, list => .valueSumCases (.listView list) .listNil
      (.listCons (.projectFirst (.var .head)) (eraseAt position (.projectSecond (.var .head))))

/-- A list with a label inserted at a position. -/
def insertAt : {Δ : Ctx} → Nat → Var Δ .nat → Val Δ (.list .nat) → Val Δ (.list .nat)
  | _, 0, label, list => .listCons (.var label) list
  | _, position + 1, label, list => .valueSumCases (.listView list) .listNil
      (.listCons (.projectFirst (.var .head)) (insertAt position label.tail (.projectSecond (.var .head))))

/-- A list relabeled in first-use order, for lists of at most `bound` entries. -/
def canonList (bound : Nat) : Val (.list .nat :: Δ) (.list .nat) :=
  letIn labels (.listFold (.lam (.lam (.listCons
      (letIn (indexReal (.tail .head) (.var (.tail (.tail .head)))) (natOf bound .head))
      (.var .head))))
    .listNil (.var (.tail .head)))

/-- The first lane. -/
def zeroLane (n : Nat) : Shape.Index [n + 1] := (⟨0, Nat.succ_pos n⟩, ())

/-- Each lane's predecessor, and the first lane its own. -/
def previousLanes (n : Nat) : Val Δ (.tensor [n + 1] (.index [n + 1])) :=
  .literal (.tensor [n + 1] (.index [n + 1])) fun lane : Fin (n + 1) =>
    ((⟨lane.val - 1, by omega⟩, ()) : Shape.Index [n + 1])

/-- A list's first `n + 1` entries as a tensor, zero past its end. -/
def tensorOf (n : Nat) (list : Val Δ (.list .nat)) : Val Δ (.tensor [n + 1] .nat) :=
  .listFold (.lam (.lam (.tabulate (.ite (.indexEq (.var .head) (.literal (.index [n + 1]) (zeroLane n)))
      (.var (.tail (.tail .head)))
      (.tensorIndex (.var (.tail .head)) (.tensorIndex (previousLanes n) (.var .head)))))))
    (.literal (.tensor [n + 1] .nat) fun _ : Fin (n + 1) => 0) list

/-! ### Readings -/

theorem natOf_admitted : ∀ (bound : Nat) (value : Var Δ .real), (natOf bound value).admitted = true
  | 0, _ => rfl
  | bound + 1, value => by
      simp only [natOf, Phrase.admitted, natOf_admitted bound value]
      rfl

theorem eraseAt_admitted : ∀ (position : Nat) {Δ : Ctx} (list : Val Δ (.list .nat)),
    (eraseAt position list).admitted = list.admitted
  | 0, _, _ => by simp only [eraseAt, Phrase.admitted]; simp [Ty.total]
  | position + 1, _, _ => by
      simp only [eraseAt, Phrase.admitted, eraseAt_admitted position]
      simp [Ty.total]

theorem insertAt_admitted : ∀ (position : Nat) {Δ : Ctx} (label : Var Δ .nat) (list : Val Δ (.list .nat)),
    (insertAt position label list).admitted = list.admitted
  | 0, _, _, _ => by simp only [insertAt, Phrase.admitted]; simp [Ty.total]
  | position + 1, _, _, _ => by
      simp only [insertAt, Phrase.admitted, insertAt_admitted position]
      simp [Ty.total]

theorem lengthReal_eval (list : Val Δ (.list .nat)) (pure : Pure (lengthReal list)) (listPure : Pure list)
    (env : Env base Δ) (items : List Nat) (listed : list.eval base listPure env = items) :
    (lengthReal list).eval base pure env = base.realLiteral (items.length : Rat) := by
  show (list.eval base listPure env).foldr (fun _ value => base.realAdd value (base.realLiteral 1))
    (base.realLiteral 0) = _
  rw [listed]
  clear listed
  induction items with
  | nil => exact congrArg Dedekind.selection.ofRat (by simp)
  | cons _ rest previous =>
      rw [List.foldr_cons, previous]
      refine (Dedekind.ofRat_add ((rest.length : Rat)) 1).symm.trans (congrArg Dedekind.selection.ofRat ?_)
      rw [List.length_cons]
      push_cast
      rfl

private theorem natEq_false {item key : Nat} (differs : item ≠ key) :
    BinaryOp.eval base BinaryOp.natEq item key = false := by
  show Nat.beq item key = false
  cases equal : Nat.beq item key
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true equal) differs

theorem countReal_eval (label : Var Δ .nat) (list : Val Δ (.list .nat)) (pure : Pure (countReal label list))
    (listPure : Pure list) (env : Env base Δ) (items : List Nat) (listed : list.eval base listPure env = items)
    (key : Nat) (keyed : label.get base env = key) :
    (countReal label list).eval base pure env = base.realLiteral ((items.count key : Nat) : Rat) := by
  simp only [countReal, Phrase.eval, Var.get]
  rw [listed, keyed]
  clear listed keyed
  induction items with
  | nil => rfl
  | cons item rest previous =>
      rw [List.foldr_cons, previous, List.count_cons]
      by_cases same : item = key
      · subst same
        simp only [Nat.beq_refl, beq_self_eq_true, ite_true]
        refine (Dedekind.ofRat_add _ 1).symm.trans (congrArg Dedekind.selection.ofRat ?_)
        push_cast
        rfl
      · simp only [natEq_false same, beq_iff_eq, same, ite_false, Nat.add_zero]

theorem indexReal_eval (label : Var Δ .nat) (list : Val Δ (.list .nat)) (pure : Pure (indexReal label list))
    (listPure : Pure list) (env : Env base Δ) (items : List Nat) (listed : list.eval base listPure env = items)
    (key : Nat) (keyed : label.get base env = key) :
    (indexReal label list).eval base pure env = base.realLiteral ((items.idxOf key : Nat) : Rat) := by
  simp only [indexReal, Phrase.eval, Var.get]
  rw [listed, keyed]
  clear listed keyed
  induction items with
  | nil => rfl
  | cons item rest previous =>
      rw [List.foldr_cons, previous, List.idxOf_cons]
      by_cases same : item = key
      · subst same
        simp only [Nat.beq_refl, beq_self_eq_true]
        rfl
      · simp only [natEq_false same, beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ↓reduceIte]
        refine (Dedekind.ofRat_add _ 1).symm.trans (congrArg Dedekind.selection.ofRat ?_)
        push_cast
        rfl

theorem natOf_eval : ∀ (bound : Nat) (value : Var Δ .real) (pure : Pure (natOf bound value))
    (env : Env base Δ) (count : Nat), count ≤ bound → value.get base env = base.realLiteral (count : Rat) →
    (natOf bound value).eval base pure env = count
  | 0, _, _, _, count, below, _ => by
      show 0 = count
      omega
  | bound + 1, value, pure, env, count, below, reads => by
      simp only [natOf, Phrase.eval, reads, realLt_ofRat]
      by_cases top : count = bound + 1
      · subst top
        rw [decide_eq_true (by push_cast; grind)]
      · rw [decide_eq_false (by
          have : (count : Rat) ≤ bound := by exact_mod_cast (show count ≤ bound by omega)
          grind)]
        exact natOf_eval bound value _ env count (by omega) reads

theorem eraseAt_eval : ∀ (position : Nat) {Δ : Ctx} (list : Val Δ (.list .nat))
    (pure : Pure (eraseAt position list)) (listPure : Pure list) (env : Env base Δ),
    (eraseAt position list).eval base pure env = (list.eval base listPure env).eraseIdx position
  | 0, _, list, pure, listPure, env => by
      simp only [eraseAt, Phrase.eval]
      cases list.eval base listPure env <;> rfl
  | position + 1, Δ, list, pure, listPure, env => by
      simp only [eraseAt, Phrase.eval]
      cases list.eval base listPure env with
      | nil => rfl
      | cons head tail =>
          exact congrArg (head :: ·) (eraseAt_eval position (Δ := .product .nat (.list .nat) :: Δ)
            _ _ rfl (((head, tail) : Nat × List Nat), env))

theorem insertAt_eval : ∀ (position : Nat) {Δ : Ctx} (label : Var Δ .nat) (list : Val Δ (.list .nat))
    (pure : Pure (insertAt position label list)) (listPure : Pure list) (env : Env base Δ),
    (insertAt position label list).eval base pure env =
      (list.eval base listPure env).insertIdx position (label.get base env)
  | 0, _, label, list, pure, listPure, env => rfl
  | position + 1, Δ, label, list, pure, listPure, env => by
      simp only [insertAt, Phrase.eval]
      cases list.eval base listPure env with
      | nil => rfl
      | cons head tail =>
          exact congrArg (head :: ·) (insertAt_eval position (Δ := .product .nat (.list .nat) :: Δ)
            label.tail _ _ rfl (((head, tail) : Nat × List Nat), env))

theorem withoutLabel_eval (pure : Pure (withoutLabel (context := Δ))) (rest : List Nat) (label : Nat)
    (env : Env base Δ) :
    (withoutLabel (context := Δ)).eval base pure (rest, (label, env)) =
      rest.filter (fun other => decide (other ≠ label)) := by
  simp only [withoutLabel, Phrase.eval, Var.get]
  induction rest with
  | nil => rfl
  | cons other rest induction =>
      rw [List.foldr_cons, induction]
      by_cases same : other = label
      · subst same
        simp only [Nat.beq_refl]
        exact (List.filter_cons_of_neg (by simp)).symm
      · simp only [natEq_false same]
        exact (List.filter_cons_of_pos (by simpa using same)).symm

theorem labels_eval (pure : Pure (labels (context := Δ))) (z : List Nat) (env : Env base Δ) :
    (labels (context := Δ)).eval base pure (z, env) = firstUse z := by
  simp only [labels, Phrase.eval, Var.get, withoutLabel_eval]
  induction z with
  | nil => rfl
  | cons label z induction =>
      rw [List.foldr_cons, induction]
      rfl

theorem firstUse_length_le : ∀ z : List Nat, (firstUse z).length ≤ z.length
  | [] => Nat.le_refl _
  | _ :: z => by
      show (List.filter _ (firstUse z)).length + 1 ≤ z.length + 1
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (firstUse_length_le z))

theorem canonList_eval (bound : Nat) (pure : Pure (canonList (Δ := Δ) bound)) (z : List Nat)
    (env : Env base Δ) (fits : z.length ≤ bound) :
    (canonList (Δ := Δ) bound).eval base pure (z, env) = canon z := by
  have entry : ∀ (x : Nat) (rest : List Nat)
      (natPure : Pure (natOf (Δ := .real :: .list .nat :: .nat :: .list .nat :: .list .nat :: Δ) bound .head))
      (indexPure : Pure (indexReal (Δ := .list .nat :: .nat :: .list .nat :: .list .nat :: Δ) (.tail .head)
        (.var (.tail (.tail .head))))),
      (natOf bound .head).eval base natPure
          ((indexReal (.tail .head) (.var (.tail (.tail .head)))).eval base indexPure
            (rest, x, firstUse z, z, env), rest, x, firstUse z, z, env) =
        (firstUse z).idxOf x := fun x rest natPure indexPure =>
    natOf_eval bound .head natPure _ _
      (Nat.le_trans List.idxOf_le_length (Nat.le_trans (firstUse_length_le z) fits))
      (indexReal_eval _ _ indexPure rfl _ (firstUse z) rfl x rfl)
  simp only [canonList, Phrase.eval, Var.get, labels_eval, entry]
  unfold canon
  generalize firstUse z = F
  exact List.map_eq_foldr.symm

theorem tensorOf_eval (n : Nat) (list : Val Δ (.list .nat)) (pure : Pure (tensorOf n list))
    (listPure : Pure list) (env : Env base Δ) :
    (tensorOf n list).eval base pure env = fun lane => List.getD (α := Nat) (list.eval base listPure env) lane.1.val 0 := by
  simp only [tensorOf, Phrase.eval, Var.get]
  induction list.eval base listPure env with
  | nil => rfl
  | cons x rest induction =>
      rw [List.foldr_cons, induction]
      funext lane
      cases equal : Shape.indexEqual [n + 1] lane
          (LiteralType.denote base (LiteralForm.index [n + 1]).kind (zeroLane n)) with
      | true =>
          have same : lane = zeroLane n := Shape.indexEqual_iff.mp equal
          subst same
          rfl
      | false =>
          have positive : lane.1.val ≠ 0 := fun zero => Bool.false_ne_true (equal.symm.trans
            (Shape.indexEqual_iff.mpr (show lane = zeroLane n from Prod.ext (Fin.ext zero) rfl)))
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero positive
          show List.getD (α := Nat) rest (lane.1.val - 1) 0 = List.getD (α := Nat) (x :: rest) lane.1.val 0
          rw [hk]
          rfl

/-! ### The site -/

section Site

open RePPL.Ch.HigherOrder (Assignment)

variable {context : Ctx} (n : Nat) (i : Fin (n + 1)) (θ d : Rat)
  (mass : Val (.nat :: Assignment (n + 1) :: context) .nnreal)

/-- The others' canonical partition, from the labels. -/
def deleted : Val (.list .nat :: context) (.list .nat) :=
  letIn (eraseAt i.val (.var .head)) (canonList (n + 1))

/-- The item re-seated at the lane's slot among the others' partition, in
first-use labels. -/
def reseated : Val (.index [n + 1] :: .list .nat :: .list .nat :: context) (.list .nat) :=
  letIn (.tensorIndex (laneLabels n) (.var .head))
    (letIn (insertAt i.val .head (.var (.tail (.tail .head)))) (canonList (n + 1)))

/-- A lane's bindings: the item's away label, the lane's slot, the lane, the
others' partition and the labels. -/
abbrev LaneCtx (context : Ctx) (n : Nat) : Ctx :=
  .nat :: .nat :: .index [n + 1] :: .list .nat :: .list .nat :: context

/-- The mass Val read beneath a lane's bindings. -/
def beneath : Renaming (.nat :: Assignment (n + 1) :: context)
    (.nat :: Assignment (n + 1) :: LaneCtx context n) :=
  Renaming.lift (Renaming.lift (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.skip _
    (Renaming.weaken _))))))

/-- The mass at the lane's slot, with the item at `label` and every other item
at its label in the others' partition. -/
def massAt (label : Var (LaneCtx context n) .nat) : Val (LaneCtx context n) .nnreal :=
  letIn (tensorOf n (insertAt i.val label (.var (.tail (.tail (.tail .head))))))
    (letIn (.var (.tail (.tail .head))) (mass.rename (beneath n)))

/-- The Pitman–Yor seat factor at the lane's slot, at rational `θ` and `d`. -/
def seatReal : Val (LaneCtx context n) .real :=
  let others : Val (LaneCtx context n) (.list .nat) := .var (.tail (.tail (.tail .head)))
  let size := lengthReal others
  let tables := lengthReal (letIn others labels)
  let position : Val (LaneCtx context n) .real := .tensorIndex (lanePositions n) (.var (.tail (.tail .head)))
  .ite (.realLt size (.real (1 / 2)))
    (.ite (.natEq (.var (.tail .head)) (.nat 0)) (.real 1) (.real 0))
    (.ite (.realLt position tables)
      (.realDiv (.realSub (countReal (.tail .head) others) (.real d)) (.realAdd (.real θ) size))
      (.ite (.realLt tables position) (.real 0)
        (.realDiv (.realAdd (.real θ) (.realMul tables (.real d))) (.realAdd (.real θ) size))))

/-- A lane's weight: its seat factor times its predictive, the mass at its slot
over the mass there with the item away at `n + 1`. -/
def laneWeight : Val (.index [n + 1] :: .list .nat :: .list .nat :: context) .nnreal :=
  letIn (.tensorIndex (laneLabels n) (.var .head)) (letIn (.nat (n + 1))
    (.nnrealMul (.toNNReal (seatReal n θ d))
      (.toNNReal (.realDiv (.nnrealToReal (massAt n i mass (.tail .head)))
        (.nnrealToReal (massAt n i mass .head))))))

/-- Every lane's weight. -/
def weights : Val (.list .nat :: .list .nat :: context) (.tensor [n + 1] .nnreal) :=
  .tabulate (laneWeight n i θ d mass)

/-- The site at item `i`: delete, draw a lane, re-seat. -/
def site : Code (.list .nat :: context) .prob (.list .nat) :=
  .bind (.ret (deleted n i))
    (.bind (Distributions.Categorical.code (n + 1) (weights n i θ d mass)) (.ret (reseated n i)))

theorem deleted_eval (pure : Pure (deleted (context := context) n i)) (z : List Nat) (env : Env base context)
    (length : z.length = n + 1) :
    (deleted n i).eval base pure (z, env) = deleteCanon i z := by
  simp only [deleted, Phrase.eval]
  rw [eraseAt_eval _ _ _ rfl, canonList_eval]
  · rfl
  · exact Nat.le_trans (List.length_eraseIdx_le _ _) (Nat.le_of_eq length)

theorem reseated_eval (pure : Pure (reseated (context := context) n i)) (lane : Shape.Index [n + 1])
    (w z : List Nat) (env : Env base context) (length : w.length = n) :
    (reseated n i).eval base pure (lane, w, z, env) = insertCanon i.val w lane.1.val := by
  simp only [reseated, Phrase.eval]
  rw [insertAt_eval _ _ _ _ rfl, canonList_eval, insertCanon, KeyCertificate.backward_snoc i length]
  · rfl
  · show (w.insertIdx i.val _).length ≤ n + 1
    rw [List.length_insertIdx_of_le_length (by omega), length]
    exact Nat.le_refl _

theorem beneath_eval (key : Nat) (assignment : Shape.Index [n + 1] → Nat) (away b : Nat)
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context) :
    Renaming.eval base (beneath (context := context) n) (key, assignment, away, b, lane, w, z, env) =
      (key, assignment, env) := by
  unfold beneath
  rw [Renaming.eval_lift, Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_skip, Renaming.eval_skip,
    Renaming.eval_skip, Renaming.eval_weaken]

theorem massAt_eval (massPure : Pure mass) (label : Var (LaneCtx context n) .nat)
    (pure : Pure (massAt n i mass label)) (away b : Nat) (lane : Shape.Index [n + 1]) (w z : List Nat)
    (env : Env base context) :
    (massAt n i mass label).eval base pure (away, b, lane, w, z, env) =
      mass.eval base massPure (b, (fun item => List.getD (α := Nat)
        (w.insertIdx i.val (label.get base (away, b, lane, w, z, env))) item.1.val 0), env) := by
  simp only [massAt, Phrase.eval]
  rw [Phrase.eval_rename, tensorOf_eval _ _ _ ((insertAt_admitted _ _ _).trans rfl), insertAt_eval _ _ _ _ rfl]
  exact congrArg (mass.eval base _) (beneath_eval n _ _ _ _ _ _ _ _)

theorem seatReal_eval (pure : Pure (seatReal (context := context) n θ d)) (away b : Nat)
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context) (valid : Valid w)
    (slot : lane.1.val = b) :
    (seatReal n θ d).eval base pure (away, b, lane, w, z, env) =
      seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w b := by
  have size := lengthReal_eval (Δ := LaneCtx context n) (.var (.tail (.tail (.tail .head)))) rfl rfl
    (away, b, lane, w, z, env) w rfl
  have tables := lengthReal_eval (Δ := LaneCtx context n) (letIn (.var (.tail (.tail (.tail .head)))) labels)
    rfl rfl (away, b, lane, w, z, env) (firstUse w) (labels_eval rfl w _)
  have count := countReal_eval (Δ := LaneCtx context n) (.tail .head) (.var (.tail (.tail (.tail .head))))
    rfl rfl (away, b, lane, w, z, env) w rfl b rfl
  rw [firstUse_valid valid, List.length_range] at tables
  have position : ∀ positionPure : Pure (lanePositions (context := LaneCtx context n) n),
      (lanePositions n).eval base positionPure (away, b, lane, w, z, env) lane = base.realLiteral (b : Rat) :=
    fun _ => by rw [← slot]; rfl
  simp only [seatReal, Phrase.eval, size, tables, count, Var.get, position, BinaryOp.eval, realLt_ofRat]
  unfold seatFactor
  by_cases empty : w = []
  · subst empty
    rw [ite_eq_left rfl, decide_eq_true (by simp; grind)]
    by_cases zero : b = 0
    · subst zero
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right zero, show Nat.beq b 0 = false from natEq_false zero]
      rfl
  · have nonempty : (1 : Rat) / 2 ≤ (w.length : Rat) := by
      have : 1 ≤ w.length := List.length_pos_iff.mpr empty
      have cast : (1 : Rat) ≤ (w.length : Rat) := by exact_mod_cast this
      grind
    rw [ite_eq_right empty, decide_eq_false (by grind)]
    by_cases below : b < PitmanYor.tables w
    · rw [ite_eq_left below, decide_eq_true (by exact_mod_cast below)]
      rfl
    · rw [ite_eq_right below, decide_eq_false (by exact_mod_cast below)]
      by_cases above : PitmanYor.tables w < b
      · rw [ite_eq_right (by omega), decide_eq_true (by exact_mod_cast above)]
        rfl
      · rw [ite_eq_left (by omega), decide_eq_false (by exact_mod_cast above)]
        have same : b = PitmanYor.tables w := by omega
        subst same
        rfl

theorem laneLabels_eval {Δ : Ctx} (pure : Pure (laneLabels (context := Δ) n)) (env : Env base Δ)
    (lane : Shape.Index [n + 1]) : (laneLabels n).eval base pure env lane = lane.1.val :=
  rfl

/-- A ratio of nonnegative reals through the reals is their ratio. -/
theorem ofReal_div (left right : NNReal) :
    NNReal.ofReal (Dedekind.div (NNReal.toReal left) (NNReal.toReal right)) = NNReal.div left right :=
  (congrArg NNReal.ofReal (NNReal.toReal_div left right)).symm.trans (NNReal.ofReal_toReal _)

theorem laneWeight_eval (massPure : Pure mass) (pure : Pure (laneWeight n i θ d mass))
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context) (valid : Valid w) :
    (laneWeight n i θ d mass).eval base pure (lane, w, z, env) =
      NNReal.mul (NNReal.ofReal (seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w lane.1.val))
        (NNReal.div
          (mass.eval base massPure (lane.1.val,
            (fun item => List.getD (α := Nat) (w.insertIdx i.val lane.1.val) item.1.val 0), env))
          (mass.eval base massPure (lane.1.val,
            (fun item => List.getD (α := Nat) (w.insertIdx i.val (n + 1)) item.1.val 0), env))) := by
  simp only [laneWeight, Phrase.eval, laneLabels_eval, Var.get]
  rw [seatReal_eval n θ d _ _ _ lane w z env valid rfl, massAt_eval n i mass massPure,
    massAt_eval n i mass massPure]
  exact congrArg (NNReal.mul _) (ofReal_div _ _)

end Site

/-! ### The site's law and the scan -/

section Law

open RePPL.Ch.HigherOrder (Assignment ofAtomicEnvironmentHom)
open Problib.Measure Problib.Inference Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind

/-- Every pure value over first-order carriers is measurable: its evaluation is
its quasi-Borel meaning read between standard-Borel carriers. -/
theorem pure_measurable {ty : Ty} (environment : FirstOrderContext Δ) (result : FirstOrder ty)
    (value : Val Δ ty) (pure : Pure value) : ValueMeasurable environment result value pure := by
  have interpretable : HigherOrder.Interpretable value := HigherOrder.Interpretable.of_pure pure
  have reading : value.eval base pure = fun raw => HigherOrder.toAtomic result
      (HigherOrder.interpret value interpretable (ofAtomicEnvironmentHom environment raw)) :=
    funext fun raw =>
      (HigherOrder.toAtomic_interpret_ofAtomic environment result value pure interpretable raw).symm
  rw [ValueMeasurable, reading]
  intro region measurable
  have measured : (QuasiBorel.Space.ofMeasurable Problib.Measure.Real.borel environment.space).toMeasurable.Measurable
      (Problib.Measure.Set.preimage (ofAtomicEnvironmentHom environment)
        (Problib.Measure.Set.preimage (HigherOrder.interpret value interpretable)
          (Problib.Measure.Set.preimage (HigherOrder.toAtomic result) region))) :=
    (ofAtomicEnvironmentHom environment).toMeasurable
      ((HigherOrder.interpret value interpretable).toMeasurable (HigherOrder.toAtomic_measurable result measurable))
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real
    (HigherOrder.context_standardBorel environment)] at measured
  exact measured

/-- Two pushforwards agree when their laws and maps agree. -/
private theorem map_eq {α β : Type} {source : Space α} {target : Space β} {left right : Measure source}
    (before after : α → β) (beforeMeasurable : MeasurableMap source target before)
    (afterMeasurable : MeasurableMap source target after) (laws : left = right)
    (maps : ∀ value, before value = after value) :
    left.map before beforeMeasurable = right.map after afterMeasurable := by
  subst laws
  obtain rfl : before = after := funext maps
  rfl

variable {context : Ctx} {result : Ty} (environment : FirstOrderContext context) (n : Nat)
  (i : Fin (n + 1)) (θ d : Rat) (mass : Val (.nat :: Assignment (n + 1) :: context) .nnreal)

theorem deleted_admitted : (deleted (context := context) n i).admitted = true := by
  simp [letIn, deleted, canonList, labels, withoutLabel, indexReal, Phrase.admitted, eraseAt_admitted,
    natOf_admitted, Ty.total]

theorem reseated_admitted : (reseated (context := context) n i).admitted = true := by
  simp [letIn, reseated, canonList, labels, withoutLabel, indexReal, laneLabels, Phrase.admitted,
    insertAt_admitted, natOf_admitted, Ty.total]

theorem weights_admitted (massPure : Pure mass) : (weights n i θ d mass).admitted = true := by
  simp [letIn, weights, laneWeight, massAt, seatReal, tensorOf, lengthReal, countReal, labels, withoutLabel,
    laneLabels, lanePositions, previousLanes, Phrase.admitted, Phrase.admitted_rename, insertAt_admitted,
    massPure, Ty.total]

/-- The site's interpretation: each value is measurable because it is pure. -/
noncomputable def siteReading (massPure : Pure mass) :
    Interpretation (FirstOrderContext.cons (.list .nat) environment) (.list .nat) (site n i θ d mass) :=
  .bind (.ret (deleted n i) (pure_measurable _ (.list .nat) _ (deleted_admitted n i)))
    (.bind (Distributions.Categorical.callInterpretation (n + 1)
        ⟨weights_admitted n i θ d mass massPure, pure_measurable _ _ _ _⟩)
      (.ret (reseated n i) (pure_measurable _ (.list .nat) _ (reseated_admitted n i))))

/-- A key's mass under a labelling is the mass Val's evaluation there. -/
theorem keyMass_eval (c : KeyCertificate context (n + 1) result) (massPure : Pure c.mass)
    (raw : Env base context) (keys : Fin (n + 1) → Nat) (key : Nat) :
    c.keyMass (ofAtomicEnvironmentHom environment raw) keys key =
      c.mass.eval base massPure (key, (fun index => keys index.1), raw) :=
  HigherOrder.toAtomic_interpret_ofAtomic
    (FirstOrderContext.cons .nat (FirstOrderContext.cons (.tensor [n + 1] .nat) environment))
    .nnreal c.mass massPure c.massI (key, (fun index => keys index.1), raw)

/-- At a partition of the others, the weights are the item's weights at the
slots: past the table count the seat factor is zero, and below it the away
label `n + 1` and the table count plus one name the same block, none. -/
theorem weights_lanes (c : KeyCertificate context (n + 1) result) (massPure : Pure c.mass)
    (pure : Pure (weights n i θ d c.mass)) (raw : Env base context) {w : List Nat} (valid : Valid w)
    (length : w.length = n) (z : List Nat) :
    (weights n i θ d c.mass).eval base pure (w, z, raw) =
      lanes c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
        (Dedekind.selection.ofRat d) i w := by
  funext lane
  have bodyPure : Pure (laneWeight n i θ d c.mass) := pure
  show (laneWeight n i θ d c.mass).eval base bodyPure (lane, w, z, raw) = _
  rw [laneWeight_eval n i θ d c.mass massPure _ lane w z raw valid]
  unfold lanes seat KeyCertificate.predictive
  by_cases beyond : PitmanYor.tables w < lane.1.val
  · have zero : NNReal.ofReal (seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w
        lane.1.val) = NNReal.zero :=
      (congrArg NNReal.ofReal (seatFactor_beyond _ _ w beyond)).trans NNReal.ofReal_zero
    rw [zero, NNReal.zero_mul, NNReal.zero_mul]
  · have bound := valid.tables_le_length
    have same := c.keyMass_congr (ofAtomicEnvironmentHom environment raw)
      (first := KeyCertificate.keysAt i w (n + 1)) (second := KeyCertificate.keysAt i w (KeyCertificate.away w))
      (firstKey := lane.1.val) (secondKey := lane.1.val) fun item => by
        unfold KeyCertificate.keysAt KeyCertificate.away
        split
        · omega
        · exact Iff.rfl
    refine congrArg (NNReal.mul _) ?_
    congr 1
    · rw [← KeyCertificate.labelsOf_insertIdx i length, keyMass_eval environment n c massPure]
      rfl
    · rw [← same, ← KeyCertificate.labelsOf_insertIdx i length, keyMass_eval environment n c massPure]
      rfl

/-- At a partition, the site's law is `siteMove`. -/
@[trust_claim] theorem site_kernel (c : KeyCertificate context (n + 1) result) (massPure : Pure c.mass)
    (raw : Env base context) {z : List Nat} (member : z ∈ partitions (n + 1)) :
    ⟦siteReading environment n i θ d c.mass massPure⟧ (z, raw) =
      siteMove c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
        (Dedekind.selection.ofRat d) i z := by
  obtain ⟨_, length⟩ := mem_partitions.mp member
  obtain ⟨othersValid, othersLength, _⟩ := siteView_valid i length
  simp only [siteReading, Interpretation.kernel]
  rw [Interpretation.bind_meaning, Interpretation.ret_meaning, Meaning.ret_bind_apply,
    Interpretation.bind_ret_apply]
  unfold siteMove
  refine map_eq _ _ _ (MeasurableMap.from_discrete _ _) ?_ fun lane => ?_
  · have law := Distributions.Categorical.call_law (n + 1)
      (environment := FirstOrderContext.cons (.list .nat) (FirstOrderContext.cons (.list .nat) environment))
      ⟨weights_admitted n i θ d c.mass massPure, pure_measurable _ _ _ _⟩
      (Distributions.Categorical.callInterpretation (n + 1)
        ⟨weights_admitted n i θ d c.mass massPure, pure_measurable _ _ _ _⟩)
    simp only [Interpretation.kernel] at law
    rw [law, Kernel.precomp_apply, deleted_eval n i _ z raw length,
      weights_lanes environment n i θ d c massPure _ raw othersValid othersLength z]
  · show (reseated n i).eval base _ (lane, (deleted n i).eval base _ (z, raw), z, raw) =
      insertCanon i.val (deleteCanon i z) lane.1.val
    rw [deleted_eval n i _ z raw length]
    exact reseated_eval n i _ lane _ z raw othersLength
  all_goals exact pure_measurable _ _ _ _

/-- A kernel over the labels and the environment, at one raw environment. -/
noncomputable def slice {β : Type} {target : Space β}
    (kernel : Kernel (Space.product Labels environment.space) target) (raw : Env base context) :
    Kernel Labels target :=
  kernel.precomp (fun z => (z, raw))
    (Space.pair_measurable (MeasurableMap.identity Labels) (MeasurableMap.constant Labels environment.space raw))

/-- Sites in item order, each reading the labels the last one left. -/
def scanCode : List (Fin (n + 1)) → Code (.list .nat :: context) .prob (.list .nat)
  | [] => .ret (.var .head)
  | i :: rest => .bind (site n i θ d mass) ((scanCode rest).rename (Renaming.lift (Renaming.weaken _)))

/-- The scan's interpretation, site by site. -/
noncomputable def scanReading (massPure : Pure mass) : (items : List (Fin (n + 1))) →
    Interpretation (FirstOrderContext.cons (.list .nat) environment) (.list .nat) (scanCode n θ d mass items)
  | [] => .ret (.var .head)
      (pure_measurable (FirstOrderContext.cons (.list .nat) environment) (.list .nat) (.var .head) rfl)
  | i :: rest => .bind (siteReading environment n i θ d mass massPure)
      ((scanReading massPure rest).rename _ _)

/-- An empty scan stays. -/
theorem scan_nil (massPure : Pure mass) (raw : Env base context) :
    slice environment ⟦scanReading environment n θ d mass massPure []⟧ raw = stay Labels :=
  Kernel.ext fun z => by
    show ⟦scanReading environment n θ d mass massPure []⟧ (z, raw) = stay Labels z
    rfl

/-- A scan is its first site, then the rest. -/
theorem scan_cons (massPure : Pure mass) (raw : Env base context) (i : Fin (n + 1))
    (rest : List (Fin (n + 1))) :
    slice environment ⟦scanReading environment n θ d mass massPure (i :: rest)⟧ raw =
      (slice environment ⟦siteReading environment n i θ d mass massPure⟧ raw).comp
        (slice environment ⟦scanReading environment n θ d mass massPure rest⟧ raw) := by
  refine Kernel.ext fun z => ?_
  show ((siteReading environment n i θ d mass massPure).meaning.bind
      ((scanReading environment n θ d mass massPure rest).rename _
        (Renaming.lift (Renaming.weaken _))).meaning).kernel (z, raw) =
    (⟦siteReading environment n i θ d mass massPure⟧ (z, raw)).bind
      (slice environment ⟦scanReading environment n θ d mass massPure rest⟧ raw)
  rw [Meaning.bind_apply]
  refine congrArg (Measure.bind _) (Kernel.ext fun labels => ?_)
  show (scanReading environment n θ d mass massPure rest).meaning.kernel
      (Renaming.eval base (Renaming.lift (Renaming.weaken (.list .nat)))
        ((labels, z, raw) : Env base (.list .nat :: .list .nat :: context))) =
    ⟦scanReading environment n θ d mass massPure rest⟧ (labels, raw)
  rw [Renaming.eval_lift, Renaming.eval_weaken]

/-- Every scan keeps the collapsed posterior, in the infinite-block regime. -/
@[trust_claim] theorem scan_invariant (c : KeyCertificate context (n + 1) result) (massPure : Pure c.mass)
    (regime : 0 ≤ Dedekind.selection.ofRat d ∧ Dedekind.selection.ofRat d < 1 ∧
      -Dedekind.selection.ofRat d < Dedekind.selection.ofRat θ)
    (raw : Env base context) : (items : List (Fin (n + 1))) →
    KernelInvariant (target c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
      (Dedekind.selection.ofRat d)) (slice environment ⟦scanReading environment n θ d c.mass massPure items⟧ raw)
  | [] => by
      rw [scan_nil]
      exact identity_invariant _
  | i :: rest => by
      rw [scan_cons]
      exact kernel_invariant_comp
        (agree_invariant c _ _ _ regime i _ fun _ member =>
          site_kernel environment n i θ d c massPure raw member)
        (scan_invariant c massPure regime raw rest)

end Law

end RePPL.Examples.CollapsedGibbs.Church
