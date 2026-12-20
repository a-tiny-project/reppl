module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.Step
public import RePPL.Distributions.PitmanYor.Labels
public import Examples.Studies.PitmanYor
public import RePPL.Distributions.Categorical.Call
public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Ch.Carrier.Stock.List
public import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

/-! # The collapsed Gibbs site as Church code

The site at item `i` is Church code over the current labels (`site`): it
deletes the item and relabels the others in first-use order (`deleted`), draws
a lane with the library's categorical code (`Distributions.Categorical.code`)
from the item's weight at each slot (`weights`), and re-seats the item at the
drawn slot in first-use order (`reseated`). The code's law at the weights is
the categorical primitive's (`Categorical.call_law`).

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
site's section keeps it (`site_invariant`). A scan is the cycle of the sites'
answers, by the library's `invariantCycle`.
-/

namespace Examples.Studies.CollapsedGibbs.Church

open RePPL

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Domain RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space Examples.Studies.PitmanYor
open Probability Probability.Real Probability.Real.Construction
open scoped Probability.Real.Grind

variable {Δ : Ctx}

/-! ### List folds -/

/-- Bind a value beneath a body. -/
abbrev letIn {first ty : Ty} (value : Val Δ first) (body : Val (first :: Δ) ty) : Val Δ ty :=
  ch% let held := value; body

/-- A list of labels as the declared list value. -/
noncomputable abbrev listOf (items : List Nat) : (Ty.list .nat).denote base :=
  Surface.Derived.ListLaw.denoteEncode base .nat items

/-- A list's length, as a real. -/
def lengthReal (list : Val Δ (.list .nat)) : Val Δ (.real .all) :=
  ch% foldr (fun (item : ℕ) (length : ℝ) => length + 1) 0 list

/-- How many entries of a list equal a label, as a real. -/
def countReal (label : Var Δ .nat) (list : Val Δ (.list .nat)) : Val Δ (.real .all) :=
  let key : Val Δ .nat := .var label
  ch% foldr (fun (item : ℕ) (count : ℝ) =>
    if item == key then count + 1 else count) 0 list

/-- A label's first position in a list, or the list's length, as a real. -/
def indexReal (label : Var Δ .nat) (list : Val Δ (.list .nat)) : Val Δ (.real .all) :=
  let key : Val Δ .nat := .var label
  ch% foldr (fun (item : ℕ) (position : ℝ) =>
    if item == key then 0 else position + 1) 0 list

/-- The natural a real names, for the naturals up to `bound`. -/
def natOf : Nat → Var Δ (.real .all) → Val Δ .nat
  | 0, _ => ch% 0
  | bound + 1, value =>
      let current : Val Δ (.real .all) := .var value
      let threshold : Rat := (bound : Rat) + 1 / 2
      let next : Nat := bound + 1
      ch% if threshold < current then next else natOf bound value

/-- A list without its entry at a position. -/
def eraseAt : {Δ : Ctx} → Nat → Val Δ (.list .nat) → Val Δ (.list .nat)
  | _, 0, list =>
      ch% match listView list with
      | inl _ => []
      | inr payload => payload.2
  | _, position + 1, list =>
      ch% match listView list with
      | inl empty => []
      | inr payload => payload.1 :: eraseAt position payload.2

/-- A list with a label inserted at a position. -/
def insertAt : {Δ : Ctx} → Nat → Var Δ .nat → Val Δ (.list .nat) → Val Δ (.list .nat)
  | _, 0, label, list =>
      let key : Val _ .nat := .var label
      ch% key :: list
  | _, position + 1, label, list =>
      ch% match listView list with
      | inl _ => []
      | inr payload => payload.1 :: insertAt position label.tail payload.2

/-- A list relabeled in first-use order, for lists of at most `bound` entries. -/
def canonList (bound : Nat) : Val (.list .nat :: Δ) (.list .nat) :=
  ch% original ⊢
    let distinct := labels
    foldr (fun (item : ℕ) (built : List ℕ) =>
      (let position := indexReal item distinct
       natOf bound position) :: built) [] original

/-- The first lane. -/
def zeroLane (n : Nat) : Shape.Index [n + 1] := (⟨0, Nat.succ_pos n⟩, ())

/-- Each lane's predecessor, and the first lane its own. -/
def previousLanes (n : Nat) : Val Δ (.tensor [n + 1] (.index [n + 1])) :=
  let lanes : Fin (n + 1) → Shape.Index [n + 1] := fun lane =>
    ((⟨lane.val - 1, by omega⟩, ()) : Shape.Index [n + 1])
  ch% lanes

/-- A list's first `n + 1` entries as a tensor, zero past its end. -/
def tensorOf (n : Nat) (list : Val Δ (.list .nat)) : Val Δ (.tensor [n + 1] .nat) :=
  let initial : Fin (n + 1) → Nat := fun _ => 0
  ch% foldr (fun (item : ℕ) (rest : ℕ^[n + 1]) =>
      ⟨(lane : Fin [n + 1]) ↦ if lane == zeroLane n then item
        else rest[(previousLanes n)[lane]]⟩)
    initial list

/-! ### Readings -/

theorem view_admitted {Δ : Ctx} (values : Val Δ (.list .nat)) :
    (Val.listView values).admitted = values.admitted :=
  Bool.eq_iff_iff.mpr (Surface.Derived.List.viewValue_pure_iff values)

theorem nil_admitted {Δ : Ctx} : (Val.listNil : Val Δ (.list .nat)).admitted = true :=
  Surface.Derived.List.nilValue_pure rfl

theorem cons_admitted {Δ : Ctx} (head : Val Δ .nat) (tail : Val Δ (.list .nat)) :
    (Val.listCons head tail).admitted = (head.admitted && tail.admitted) :=
  Bool.eq_iff_iff.mpr
    ((Surface.Derived.List.consValue_pure_iff head tail).trans Bool.and_eq_true_iff.symm)

theorem fields_total : (List.Declaration.fields Ty.nat).total = true := rfl

theorem natOf_admitted :
    ∀ (bound : Nat) (value : Var Δ (.real .all)), (natOf bound value).admitted = true
  | 0, _ => rfl
  | bound + 1, value => by simp only [natOf, Phrase.admitted, natOf_admitted bound value] <;> rfl

theorem eraseAt_admitted :
    ∀ (position : Nat) {Δ : Ctx} (list : Val Δ (.list .nat)),
      (eraseAt position list).admitted = list.admitted
  | 0, _, _ => by
      simp only [eraseAt, Phrase.admitted, view_admitted, nil_admitted]
      simp [Ty.total, fields_total]
  | position + 1, _, _ => by
      simp only [eraseAt, Phrase.admitted, view_admitted, nil_admitted, cons_admitted,
        eraseAt_admitted position]
      simp [Ty.total, fields_total]

theorem insertAt_admitted :
    ∀ (position : Nat) {Δ : Ctx} (label : Var Δ .nat) (list : Val Δ (.list .nat)),
      (insertAt position label list).admitted = list.admitted
  | 0, _, _, _ => by
      simp only [insertAt, cons_admitted]
      rfl
  | position + 1, _, _, _ => by
      simp only [insertAt, Phrase.admitted, view_admitted, nil_admitted, cons_admitted,
        insertAt_admitted position]
      simp [Ty.total, fields_total]

private theorem fold_eval {Δ : Ctx} {result : Ty}
    {step : Val Δ (.arrow .nat (.arrow result result))} {initial : Val Δ result}
    {values : Val Δ (List.Declaration.ty .nat)}
    (pure : Pure (Surface.Derived.List.foldValue step initial values)) (env : Env base Δ) :
    (Surface.Derived.List.foldValue step initial values).eval base pure env =
      (Surface.Derived.ListLaw.denoteDecode base .nat
          (values.eval base ((Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure).2.2
            env)).foldr
        (step.eval base ((Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure).1 env)
        (initial.eval base ((Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure).2.1 env) :=
  Surface.Derived.ListLaw.eval_foldValue base _ _ _ env

private theorem ratLiteral_val {d : Domain} (q : RatIn d) :
    (LiteralForm.denote base (LiteralForm.real (place := .top) d) q).val = base.rat q.val :=
  rfl

/-- A fold over reals reads as the rational fold its step tracks. -/
private theorem foldr_reads {α : Type} (step : α → base.Refined .all → base.Refined .all)
    (initial : base.Refined .all) (next : α → Rat → Rat) (start : Rat)
    (stepVal : ∀ item value (q : Rat),
      value.val = base.rat q → (step item value).val = base.rat (next item q))
    (initialVal : initial.val = base.rat start) :
    ∀ items : List α, (items.foldr step initial).val = base.rat (items.foldr next start)
  | [] => initialVal
  | item :: rest => stepVal item _ _ (foldr_reads step initial next start stepVal initialVal rest)

private theorem add_one_reads (value : base.Refined .all) (q : Rat)
    (read : value.val = base.rat q) : base.add value.val (base.rat 1) = base.rat (q + 1) := by
  rw [read]
  exact (Dedekind.ofRat_add q 1).symm

private theorem natEq_false {item key : Nat} (differs : item ≠ key) :
    BinaryOp.eval base BinaryOp.natEq item key = false := by
  show Nat.beq item key = false
  cases equal : Nat.beq item key
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true equal) differs

private theorem natEq_true (item : Nat) : BinaryOp.eval base BinaryOp.natEq item item = true :=
  Nat.beq_refl item

theorem lengthReal_eval (list : Val Δ (.list .nat)) (pure : Pure (lengthReal list))
    (listPure : Pure list) (env : Env base Δ) (items : List Nat)
    (listed : list.eval base listPure env = listOf items) :
    ((lengthReal list).eval base pure env).val = base.rat (items.length : Rat) := by
  simp only [lengthReal] at pure ⊢
  rw [fold_eval, listed, Surface.Derived.ListLaw.denoteDecode_encode]
  refine (foldr_reads _ _ (fun _ q => q + 1) 0 (fun _ value q read => ?_)
      (by simp only [phrase_eval, ratLiteral_val]) items).trans
    ?_
  · simp only [phrase_eval, Var.get]
    exact add_one_reads value q read
  · clear listed
    congr 1
    induction items with
    | nil => rfl
    | cons _ rest previous =>
        rw [List.foldr_cons, previous, List.length_cons]
        push_cast
        rfl

theorem countReal_eval (label : Var Δ .nat) (list : Val Δ (.list .nat))
    (pure : Pure (countReal label list)) (listPure : Pure list) (env : Env base Δ)
    (items : List Nat) (listed : list.eval base listPure env = listOf items) (key : Nat)
    (keyed : label.get base env = key) :
    ((countReal label list).eval base pure env).val = base.rat ((items.count key : Nat) : Rat) := by
  simp only [countReal] at pure ⊢
  rw [fold_eval, listed, Surface.Derived.ListLaw.denoteDecode_encode]
  refine (foldr_reads _ _ (fun item q => if item = key then q + 1 else q) 0
      (fun item value q read => ?_) (by simp only [phrase_eval, ratLiteral_val]) items).trans
    ?_
  · simp only [phrase_eval, Phrase.eval_rename, JDen.comap, Renaming.eval_skip,
      Renaming.eval_weaken, Var.get, Ty.share, keyed]
    by_cases same : item = key
    · subst same
      rw [natEq_true, ite_eq_left rfl]
      exact add_one_reads value q read
    · simp only [natEq_false same, same, ite_false]
      exact read
  · clear listed
    congr 1
    induction items with
    | nil => rfl
    | cons item rest previous =>
        rw [List.foldr_cons, previous, List.count_cons]
        by_cases same : item = key
        · subst same
          simp only [ite_true, beq_self_eq_true]
          push_cast
          rfl
        · simp only [same, ite_false, beq_iff_eq, Nat.add_zero]

theorem indexReal_eval (label : Var Δ .nat) (list : Val Δ (.list .nat))
    (pure : Pure (indexReal label list)) (listPure : Pure list) (env : Env base Δ)
    (items : List Nat) (listed : list.eval base listPure env = listOf items) (key : Nat)
    (keyed : label.get base env = key) :
    ((indexReal label list).eval base pure env).val = base.rat ((items.idxOf key : Nat) : Rat) := by
  simp only [indexReal] at pure ⊢
  rw [fold_eval, listed, Surface.Derived.ListLaw.denoteDecode_encode]
  refine (foldr_reads _ _ (fun item q => if item = key then 0 else q + 1) 0
      (fun item value q read => ?_) (by simp only [phrase_eval, ratLiteral_val]) items).trans
    ?_
  · simp only [phrase_eval, Phrase.eval_rename, JDen.comap, Renaming.eval_skip,
      Renaming.eval_weaken, Var.get, Ty.share, keyed]
    by_cases same : item = key
    · subst same
      rw [natEq_true, ite_eq_left rfl]
      rfl
    · simp only [natEq_false same, same, ite_false]
      exact add_one_reads value q read
  · clear listed
    congr 1
    induction items with
    | nil => rfl
    | cons item rest previous =>
        rw [List.foldr_cons, previous, List.idxOf_cons]
        by_cases same : item = key
        · subst same
          simp only [ite_true, beq_self_eq_true]
          rfl
        · simp only [same, ite_false, beq_eq_false_iff_ne.mpr same]
          push_cast
          rfl

theorem natOf_eval :
    ∀ (bound : Nat) (value : Var Δ (.real .all)) (pure : Pure (natOf bound value))
      (env : Env base Δ) (count : Nat),
      count ≤ bound →
        (value.get base env).val = base.rat (count : Rat) →
        (natOf bound value).eval base pure env = count
  | 0, _, _, _, count, below, _ => by
      simp only [natOf, phrase_eval]
      show 0 = count
      omega
  | bound + 1, value, pure, env, count, below, reads => by
      simp only [natOf, phrase_eval, BinaryOp.eval, reads, ratLiteral_val, realLt_ofRat]
      by_cases top : count = bound + 1
      · subst top
        rw [decide_eq_true (by push_cast; grind)]
        rfl
      · rw [decide_eq_false (by
          have : (count : Rat) ≤ bound := by exact_mod_cast (show count ≤ bound by omega)
          grind)]
        exact natOf_eval bound value _ env count (by omega) reads

/-- A list's view: empty, or its head and tail. -/
noncomputable def viewOf : List Nat → (Ty.sum .unit (.product .nat (.list .nat))).denote base
  | [] => Sum.inl ()
  | head :: tail => Sum.inr (head, listOf tail)

private theorem view_eval {Δ : Ctx} (list : Val Δ (.list .nat)) (pure : Pure (Val.listView list))
    (listPure : Pure list) (env : Env base Δ) (items : List Nat)
    (listed : list.eval base listPure env = listOf items) :
    (Val.listView list).eval base pure env = viewOf items := by
  refine (Surface.Derived.ListLaw.eval_viewValue base pure env).trans ?_
  rw [listed, Surface.Derived.ListLaw.denoteDecode_encode]
  cases items <;> rfl

theorem eraseAt_eval :
    ∀ (position : Nat) {Δ : Ctx} (list : Val Δ (.list .nat)) (pure : Pure (eraseAt position list))
      (listPure : Pure list) (env : Env base Δ) (items : List Nat),
      list.eval base listPure env = listOf items →
        (eraseAt position list).eval base pure env = listOf (items.eraseIdx position)
  | 0, _, list, pure, listPure, env, items, listed => by
      simp only [eraseAt, phrase_eval]
      rw [view_eval list _ listPure env items listed]
      cases items with
      | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
      | cons head tail => rfl
  | position + 1, Δ, list, pure, listPure, env, items, listed => by
      simp only [eraseAt, phrase_eval]
      rw [view_eval list _ listPure env items listed]
      cases items with
      | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
      | cons head tail =>
          simp only [viewOf]
          refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
          rw [eraseAt_eval position (Δ := .product .nat (.list .nat) :: Δ)
              (.projectSecond (.var .head)) _ rfl ((head, listOf tail), env) tail
              (by simp only [phrase_eval, Var.get]),
            Surface.Derived.ListLaw.denoteDecode_encode, List.eraseIdx_cons_succ]
          simp only [phrase_eval, Var.get]

theorem insertAt_eval :
    ∀ (position : Nat) {Δ : Ctx} (label : Var Δ .nat) (list : Val Δ (.list .nat))
      (pure : Pure (insertAt position label list)) (listPure : Pure list) (env : Env base Δ)
      (items : List Nat),
      list.eval base listPure env = listOf items →
        (insertAt position label list).eval base pure env =
          listOf (items.insertIdx position (label.get base env))
  | 0, _, label, list, pure, listPure, env, items, listed => by
      simp only [insertAt]
      refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
      rw [listed, Surface.Derived.ListLaw.denoteDecode_encode, List.insertIdx_zero]
      simp only [phrase_eval]
  | position + 1, Δ, label, list, pure, listPure, env, items, listed => by
      simp only [insertAt, phrase_eval]
      rw [view_eval list _ listPure env items listed]
      cases items with
      | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
      | cons head tail =>
          simp only [viewOf]
          refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
          rw [insertAt_eval position (Δ := .product .nat (.list .nat) :: Δ) label.tail
              (.projectSecond (.var .head)) _ rfl ((head, listOf tail), env) tail
              (by simp only [phrase_eval, Var.get]),
            Surface.Derived.ListLaw.denoteDecode_encode, List.insertIdx_succ_cons]
          simp only [phrase_eval, Var.get]

theorem withoutLabel_eval (pure : Pure (withoutLabel (context := Δ))) (rest : List Nat)
    (label : Nat) (env : Env base Δ) :
    (withoutLabel (context := Δ)).eval base pure (listOf rest, (label, env)) =
      listOf (rest.filter (fun other => decide (other ≠ label))) := by
  simp only [withoutLabel] at pure ⊢
  rw [fold_eval]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.denoteDecode_encode]
  generalize listOf rest = values
  induction rest with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
  | cons other rest induction =>
      rw [List.foldr_cons, induction]
      by_cases same : other = label
      · subst same
        rw [natEq_true]
        exact congrArg listOf (List.filter_cons_of_neg (by simp)).symm
      · simp only [natEq_false same]
        refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
        simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode]
        exact congrArg listOf (List.filter_cons_of_pos (by simpa using same)).symm

theorem labels_eval (pure : Pure (labels (context := Δ))) (z : List Nat) (env : Env base Δ) :
    (labels (context := Δ)).eval base pure (listOf z, env) = listOf (firstUse z) := by
  simp only [labels] at pure ⊢
  rw [fold_eval]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.denoteDecode_encode]
  generalize listOf z = values
  induction z with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
  | cons label z induction =>
      rw [List.foldr_cons, induction]
      refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
      rw [withoutLabel_eval _ (firstUse z) label, Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [phrase_eval, Var.get]
      rfl

theorem firstUse_length_le : ∀ z : List Nat, (firstUse z).length ≤ z.length
  | [] => Nat.le_refl _
  | _ :: z => by
      show (List.filter _ (firstUse z)).length + 1 ≤ z.length + 1
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (firstUse_length_le z))

theorem canonList_eval (bound : Nat) (pure : Pure (canonList (Δ := Δ) bound)) (z : List Nat)
    (env : Env base Δ) (fits : z.length ≤ bound) :
    (canonList (Δ := Δ) bound).eval base pure (listOf z, env) = listOf (canon z) := by
  have short : (firstUse z).length ≤ bound := Nat.le_trans (firstUse_length_le z) fits
  clear fits
  simp only [canonList, phrase_eval, labels_eval, Ty.share]
  rw [fold_eval]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.denoteDecode_encode]
  unfold canon
  generalize firstUse z = F at short ⊢
  generalize listOf z = values
  induction z with
  | nil => exact Surface.Derived.ListLaw.eval_nilValue base _ _
  | cons x rest induction =>
      rw [List.foldr_cons, induction, List.map_cons]
      refine (Surface.Derived.ListLaw.eval_consValue base _ _).trans ?_
      simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.denoteDecode_encode]
      congr 2
      exact natOf_eval bound .head _ _ _ (Nat.le_trans List.idxOf_le_length short)
        (indexReal_eval _ _ _ rfl _ F (by simp only [phrase_eval, Var.get]) x rfl)

theorem tensorOf_eval (n : Nat) (list : Val Δ (.list .nat)) (pure : Pure (tensorOf n list))
    (listPure : Pure list) (env : Env base Δ) (items : List Nat)
    (listed : list.eval base listPure env = listOf items) :
    (tensorOf n list).eval base pure env = fun lane => List.getD (α := Nat) items lane.1.val 0 := by
  simp only [tensorOf] at pure ⊢
  rw [fold_eval, listed, Surface.Derived.ListLaw.denoteDecode_encode]
  simp only [previousLanes, phrase_eval, Var.get, Ty.share]
  clear listed
  induction items with
  | nil => rfl
  | cons x rest induction =>
      rw [List.foldr_cons, induction]
      funext lane
      cases equal : Shape.indexEqual [n + 1] lane
          (LiteralForm.denote base (LiteralForm.index (place := .top) [n + 1]) (zeroLane n)) with
      | true =>
          have same : lane = zeroLane n := Shape.indexEqual_iff.mp equal
          subst same
          rfl
      | false =>
          have positive : lane.1.val ≠ 0 := fun zero =>
            Bool.false_ne_true (equal.symm.trans
              (Shape.indexEqual_iff.mpr (show lane = zeroLane n from Prod.ext (Fin.ext zero) rfl)))
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero positive
          rcases lane with ⟨⟨m, bound⟩, ⟨⟩⟩
          simp only at hk
          subst hk
          rfl

/-! ### The site -/

section Site

open Examples.Studies.CollapsedFilter.Support (Assignment)

variable {context : Ctx} (n : Nat) (i : Fin (n + 1)) (θ d : Rat)
  (mass : Val (.nat :: Assignment (n + 1) :: context) (.real .nonneg))

/-- The others' canonical partition, from the labels. -/
def deleted : Val (.list .nat :: context) (.list .nat) :=
  ch% current ⊢
    let others := eraseAt i.val current
    canonList (n + 1)

/-- The item re-seated at the lane's slot among the others' partition, in
first-use labels. -/
def reseated : Val (.index [n + 1] :: .list .nat :: .list .nat :: context) (.list .nat) :=
  ch% others, lane ⊢
    let slot := (laneLabels (n := n))[lane]
    let labels := insertAt i.val slot others
    canonList (n + 1)

/-- A lane's bindings: the item's away label, the lane's slot, the lane, the
others' partition and the labels. -/
abbrev LaneCtx (context : Ctx) (n : Nat) : Ctx :=
  .nat :: .nat :: .index [n + 1] :: .list .nat :: .list .nat :: context

/-- The mass Val read beneath a lane's bindings. -/
def beneath :
    Renaming (.nat :: Assignment (n + 1) :: context)
      (.nat :: Assignment (n + 1) :: LaneCtx context n) :=
  Renaming.lift (Renaming.lift
    (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _))))))

/-- The mass at the lane's slot, with the item at `label` and every other item
at its label in the others' partition. -/
def massAt (label : Var (LaneCtx context n) .nat) : Val (LaneCtx context n) (.real .nonneg) :=
  let others : Val (LaneCtx context n) (.list .nat) :=
    ch% original, others, lane, slot, away ⊢ others
  let inserted := insertAt i.val label others
  ch% original, others, lane, slot, away ⊢
    let assignment := tensorOf n inserted
    let key := slot
    mass.rename (beneath n)

/-- The Pitman–Yor seat factor, as `seatReal`, its two quotients divided by
the classified `θ + |others|`. The zero arm returns `0`, so the factor reads
the same `seatFactor`. The first customer never reaches the classification:
the outer test `|others| < 1/2` seats it at slot zero, as `seatFactor`'s
`z = []` case does (`PitmanYor/Exchange.lean`). Beneath that test
`|others| ≥ 1`, so the zero arm is reached only where `θ + |others| = 0`,
outside the Pitman–Yor regime `0 ≤ d < 1`, `θ > -d`, and `seatFactor` makes
no claim there. The positivity lemmas assume that regime
(`seatFactor_positive`), and there `θ + |others| > 1 - d > 0`, so the arm is
dead. -/
def seatRealBody (size tables position occupied : Val (LaneCtx context n) (.real .all)) :
    Val (LaneCtx context n) (.real .all) :=
  ch% original, others, lane, slot, away ⊢
    if size < (1/2 : ℝ) then (if slot == 0 then 1 else 0)
    else match toNonzero? (θ + size) with
      | inl zero => 0
      | inr total =>
          if position < tables then (occupied - d) / total
          else if tables < position then 0
          else (θ + tables * d) / total

def seatReal : Val (LaneCtx context n) (.real .all) :=
  let others : Val (LaneCtx context n) (.list .nat) :=
    ch% original, others, lane, slot, away ⊢ others
  let size := lengthReal others
  let tables := lengthReal (letIn others labels)
  let position : Val (LaneCtx context n) (.real .all) :=
    ch% original, others, lane, slot, away ⊢ (lanePositions (n := n))[lane]
  let occupied : Val (LaneCtx context n) (.real .all) :=
    ch% original, others, lane, slot, away ⊢ countReal slot others
  seatRealBody n θ d size tables position occupied

/-- A lane's weight, as `laneWeight`, with the mass ratio as
`Code.weightQuotient`. The mass with the item away at `n + 1` is positive at
every reachable partition, so the quotient's zero arm is dead there; it
returns `0`, today's value. -/
def laneWeight : Val (.index [n + 1] :: .list .nat :: .list .nat :: context) (.real .nonneg) :=
  let numerator : Val (LaneCtx context n) (.real .nonneg) :=
    ch% original, others, lane, slot, away ⊢ (massAt n i mass) slot
  let denominator : Val (LaneCtx context n) (.real .nonneg) :=
    ch% original, others, lane, slot, away ⊢ (massAt n i mass) away
  let ratio := Code.weightQuotient numerator Renaming.id denominator
  let next := n + 1
  ch% original, others, lane ⊢
    let slot := (laneLabels (n := n))[lane]
    let away := next
    toNNReal (seatReal n θ d) * ratio

/-- Every lane's weight. -/
def weights : Val (.list .nat :: .list .nat :: context) (.tensor [n + 1] (.real .nonneg)) :=
  ch% ⟨(lane : Fin [n + 1]) ↦ laneWeight n i θ d mass⟩

/-- The site at item `i`: delete, draw a lane, re-seat. -/
def site : Code (.list .nat :: context) .prob (.list .nat) :=
  ch% do
    let others := deleted n i
    let lane ← Distributions.Categorical.Code.code (n + 1) (weights n i θ d mass)
    return reseated n i

theorem deleted_eval (pure : Pure (deleted (context := context) n i)) (z : List Nat)
    (env : Env base context) (length : z.length = n + 1) :
    (deleted n i).eval base pure (listOf z, env) = listOf (deleteCanon i z) := by
  simp only [deleted, phrase_eval]
  rw [eraseAt_eval _ _ _ rfl _ z (by simp only [phrase_eval, Var.get]), canonList_eval]
  · rfl
  · exact Nat.le_trans (List.length_eraseIdx_le _ _) (Nat.le_of_eq length)

theorem laneLabels_eval {Δ : Ctx} (pure : Pure (laneLabels (context := Δ) (n := n)))
    (env : Env base Δ) (lane : Shape.Index [n + 1]) :
    (laneLabels (n := n)).eval base pure env lane = lane.1.val := by
  simp only [laneLabels, phrase_eval]
  rfl

theorem reseated_eval (pure : Pure (reseated (context := context) n i)) (lane : Shape.Index [n + 1])
    (w z : List Nat) (env : Env base context) (length : w.length = n) :
    (reseated n i).eval base pure (lane, listOf w, listOf z, env) =
      listOf (insertCanon i.val w lane.1.val) := by
  simp only [reseated, phrase_eval, laneLabels_eval, Ty.share]
  rw [insertAt_eval _ _ _ _ rfl _ w (by simp only [phrase_eval, Var.get]), canonList_eval]
  · simp only [Var.get]
    rw [insertCanon, Likelihood.KeyCertificate.backward_snoc i length]
  · simp only [Var.get]
    rw [List.length_insertIdx_of_le_length (by omega), length]
    exact Nat.le_refl _

theorem beneath_eval (key : Nat) (assignment : Shape.Index [n + 1] → Nat) (away b : Nat)
    (lane : Shape.Index [n + 1]) (w z : (Ty.list .nat).denote base) (env : Env base context) :
    Renaming.eval base (beneath (context := context) n)
        (key, assignment, away, b, lane, w, z, env) = (key, assignment, env) := by
  unfold beneath
  rw [Renaming.eval_lift, Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_skip,
    Renaming.eval_skip, Renaming.eval_skip, Renaming.eval_weaken]

theorem massAt_eval (massPure : Pure mass) (label : Var (LaneCtx context n) .nat)
    (pure : Pure (massAt n i mass label)) (away b : Nat) (lane : Shape.Index [n + 1])
    (w z : List Nat) (env : Env base context) :
    (massAt n i mass label).eval base pure (away, b, lane, listOf w, listOf z, env) =
      mass.eval base massPure
        (b,
          (fun item =>
            List.getD (α := Nat)
              (w.insertIdx i.val (label.get base (away, b, lane, listOf w, listOf z, env)))
              item.1.val 0),
          env) := by
  simp only [massAt, phrase_eval]
  rw [Phrase.eval_rename,
    tensorOf_eval _ _ _ ((insertAt_admitted _ _ _).trans rfl) _ _
      (insertAt_eval _ _ _ _ rfl _ w (by simp only [phrase_eval, Var.get]))]
  simp only [phrase_eval, Var.get, Ty.share]
  exact congrArg (mass.eval base _) (beneath_eval n _ _ _ _ _ _ _ _)

private theorem classifyNonzero_zero : base.classify .nonzero Dedekind.zero = .inl () :=
  classify_of_not_holds (holds := Domain.Holds .nonzero) fun away => away rfl

private theorem classifyNonzero_away {value : DomainReal} (away : value ≠ Dedekind.zero) :
    base.classify .nonzero value = .inr ⟨value, away⟩ :=
  classify_of_holds (holds := Domain.Holds .nonzero) away

private theorem rat_zero_lt_half : (0 : Rat) < (1 : Rat) / 2 := by
  grind

private theorem rat_not_lt_half_of_pos {k : Nat} (pos : 1 ≤ k) : ¬ ((k : Rat) < (1 : Rat) / 2) := by
  have cast : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast pos
  grind

private theorem rat_nat_lt_iff (a b : Nat) : ((a : Rat) < (b : Rat)) ↔ a < b := by
  exact_mod_cast Iff.rfl

private theorem seatRealBody_eval (size tables position occupied : Val (LaneCtx context n) (.real .all))
    (pure : Pure (seatRealBody (context := context) n θ d size tables position occupied)) (away b : Nat)
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context)
    (hSize : ∀ p : Pure size, (size.eval base p (away, b, lane, listOf w, listOf z, env)).val =
      base.rat (w.length : Rat))
    (hTables : ∀ p : Pure tables, (tables.eval base p (away, b, lane, listOf w, listOf z, env)).val =
      base.rat (Probability.Measure.Exchangeable.PitmanYor.tables w : Rat))
    (hPos : ∀ p : Pure position, (position.eval base p (away, b, lane, listOf w, listOf z, env)).val =
      base.rat (b : Rat))
    (hOcc : ∀ p : Pure occupied, (occupied.eval base p (away, b, lane, listOf w, listOf z, env)).val =
      base.rat ((w.count b : Nat) : Rat)) :
    ((seatRealBody n θ d size tables position occupied).eval base pure
        (away, b, lane, listOf w, listOf z, env)).val =
      seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w b := by
  simp only [seatRealBody, phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval, Phrase.weaken,
    Phrase.eval_rename, JDen.comap, Renaming.eval_weaken, hSize, hTables, hPos, hOcc,
    ratLiteral_val, realLt_ofRat]
  unfold seatFactor
  by_cases empty : w = []
  · subst empty
    rw [ite_eq_left rfl, show (([] : List Nat).length : Rat) = 0 from rfl,
      decide_eq_true rat_zero_lt_half]
    dsimp only
    by_cases zero : b = 0
    · subst zero
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right zero,
        show Nat.beq b (LiteralForm.denote base (LiteralForm.nat (place := .top)) 0) = false
          from natEq_false
            (show b ≠ LiteralForm.denote base (LiteralForm.nat (place := .top)) 0 from zero)]
      rfl
  · rw [ite_eq_right empty,
      decide_eq_false (rat_not_lt_half_of_pos (List.length_pos_iff.mpr empty))]
    dsimp only
    by_cases vanishes : base.add (base.rat θ) (base.rat (w.length : Rat)) = Dedekind.zero
    · have divisor : Dedekind.selection.ofRat θ + (w.length : Dedekind.selection.Carrier) =
          Dedekind.zero := vanishes
      have quotient : ∀ value : Dedekind.selection.Carrier,
          value / (Dedekind.selection.ofRat θ + (w.length : Dedekind.selection.Carrier)) =
            base.rat 0 := fun value => by
        rw [divisor]
        exact (Dedekind.div_zero value).trans Dedekind.ofRat_zero.symm
      rw [vanishes, classifyNonzero_zero]
      dsimp only
      by_cases below : b < Probability.Measure.Exchangeable.PitmanYor.tables w
      · rw [ite_eq_left below, quotient]
        rfl
      · rw [ite_eq_right below]
        by_cases above : Probability.Measure.Exchangeable.PitmanYor.tables w < b
        · rw [ite_eq_right (by omega)]
          rfl
        · rw [ite_eq_left (by omega), quotient]
          rfl
    · rw [classifyNonzero_away vanishes]
      dsimp only
      by_cases below : b < Probability.Measure.Exchangeable.PitmanYor.tables w
      · rw [ite_eq_left below,
          decide_eq_true ((rat_nat_lt_iff b (Probability.Measure.Exchangeable.PitmanYor.tables w)).mpr below)]
        rfl
      · rw [ite_eq_right below,
          decide_eq_false (mt (rat_nat_lt_iff b (Probability.Measure.Exchangeable.PitmanYor.tables w)).mp below)]
        dsimp only
        by_cases above : Probability.Measure.Exchangeable.PitmanYor.tables w < b
        · rw [ite_eq_right (by omega),
            decide_eq_true ((rat_nat_lt_iff (Probability.Measure.Exchangeable.PitmanYor.tables w) b).mpr above)]
          rfl
        · rw [ite_eq_left (by omega),
            decide_eq_false (mt (rat_nat_lt_iff (Probability.Measure.Exchangeable.PitmanYor.tables w) b).mp above)]
          rfl

/-- The ported seat factor is the Pitman–Yor seat factor at the lane's slot.
Where `θ + |others|` is zero, its zero arm and `seatFactor`'s division by zero
both read `0`. -/
theorem seatReal_eval (pure : Pure (seatReal (context := context) n θ d)) (away b : Nat)
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context) (valid : Valid w)
    (slot : lane.1.val = b) :
    ((seatReal n θ d).eval base pure (away, b, lane, listOf w, listOf z, env)).val =
      seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w b :=
  seatRealBody_eval n θ d _ _ _ _ pure away b lane w z env
    (fun _ =>
      lengthReal_eval (Δ := LaneCtx context n) (.var (.tail (.tail (.tail .head)))) rfl rfl
        (away, b, lane, listOf w, listOf z, env) w (by simp only [phrase_eval, Var.get]))
    (fun _ => by
      have tables :=
        lengthReal_eval (Δ := LaneCtx context n) (letIn (.var (.tail (.tail (.tail .head)))) labels) rfl
          rfl (away, b, lane, listOf w, listOf z, env) (firstUse w)
          (by simp only [letIn, phrase_eval, Var.get]; exact labels_eval rfl w _)
      rw [firstUse_valid valid, List.length_range] at tables
      exact tables)
    (fun _ => by
      simp only [phrase_eval, Var.get]
      rw [← slot]
      simp only [lanePositions, phrase_eval]
      rfl)
    (fun _ =>
      countReal_eval (Δ := LaneCtx context n) (.tail .head)
        (.var (.tail (.tail (.tail .head)))) rfl rfl (away, b, lane, listOf w, listOf z, env) w
        (by simp only [phrase_eval, Var.get]) b rfl)

/-- A ratio of nonnegative reals through the reals is their ratio. -/
theorem ofReal_div (left right : NNReal) :
    NNReal.ofReal (Dedekind.div (NNReal.toReal left) (NNReal.toReal right)) =
      NNReal.div left right :=
  (congrArg NNReal.ofReal (NNReal.toReal_div left right)).symm.trans (NNReal.ofReal_toReal _)

/-- A lane's ported weight is its seat factor times the mass quotient, as
`laneWeight_eval`. -/
theorem laneWeight_eval (massPure : Pure mass) (pure : Pure (laneWeight n i θ d mass))
    (lane : Shape.Index [n + 1]) (w z : List Nat) (env : Env base context) (valid : Valid w) :
    (laneWeight n i θ d mass).eval base pure (lane, listOf w, listOf z, env) =
      NNReal.mul
        (NNReal.ofReal
          (seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w lane.1.val))
        (NNReal.div
          (mass.eval base massPure
            (lane.1.val,
              (fun item => List.getD (α := Nat) (w.insertIdx i.val lane.1.val) item.1.val 0), env))
          (mass.eval base massPure
            (lane.1.val,
              (fun item => List.getD (α := Nat) (w.insertIdx i.val (n + 1)) item.1.val 0),
              env))) := by
  have massAtPure : ∀ label, Pure (massAt n i mass label) := fun label => by
    change Phrase.admitted _ = true
    simp [massAt, tensorOf, previousLanes, Phrase.admitted, Phrase.admitted_rename,
      insertAt_admitted, massPure, Ty.total, fields_total]
  simp only [laneWeight, phrase_eval, laneLabels_eval, Var.get, Ty.share]
  apply Subtype.ext
  dsimp only [BinaryOp.eval, UnaryOp.eval]
  rw [seatReal_eval n θ d _ _ _ lane w z env valid rfl,
    Code.weightQuotient_eval _ _ _ _ (massAtPure _) (massAtPure _), Renaming.eval_id,
    massAt_eval n i mass massPure, massAt_eval n i mass massPure]
  exact congrArg (base.mul _) (congrArg Subtype.val (ofReal_div _ _))

end Site

/-! ### The site's law and the scan -/

section Law

open Examples.Studies.CollapsedFilter.Support (Assignment)
open RePPL.Ch.Meaning.FirstOrder.Values (ofAtomicEnvironmentHom)
open Probability.Measure Probability.Inference Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

/-- Two pushforwards agree when their laws and maps agree. -/
private theorem map_eq {α β : Type} {source : Space α} {target : Space β}
    {left right : Measure source} (before after : α → β)
    (beforeMeasurable : MeasurableMap source target before)
    (afterMeasurable : MeasurableMap source target after) (laws : left = right)
    (maps : ∀ value, before value = after value) :
    left.map before beforeMeasurable = right.map after afterMeasurable := by
  subst laws
  obtain rfl : before = after := funext maps
  rfl

variable {context : Ctx} {result : Ty} (environment : FirstOrderContext context) (n : Nat)
  (i : Fin (n + 1)) (θ d : Rat) (mass : Val (.nat :: Assignment (n + 1) :: context) (.real .nonneg))

theorem deleted_admitted : (deleted (context := context) n i).admitted = true := by
  simp [deleted, canonList, labels, withoutLabel, indexReal, Phrase.admitted,
    Phrase.admitted_rename, eraseAt_admitted, natOf_admitted, cons_admitted, nil_admitted, Ty.total,
    fields_total]

theorem reseated_admitted : (reseated (context := context) n i).admitted = true := by
  simp [reseated, canonList, labels, withoutLabel, indexReal, laneLabels, Phrase.admitted,
    Phrase.admitted_rename, insertAt_admitted, natOf_admitted, cons_admitted, nil_admitted,
    Ty.total, fields_total]

theorem weights_admitted (massPure : Pure mass) : (weights n i θ d mass).admitted = true := by
  simp [letIn, weights, laneWeight, massAt, seatReal, seatRealBody, tensorOf, lengthReal, countReal, labels,
    withoutLabel, laneLabels, lanePositions, previousLanes, Code.weightQuotient, Phrase.weaken,
    Phrase.admitted, Phrase.admitted_rename, insertAt_admitted, cons_admitted, nil_admitted,
    massPure, Ty.total, fields_total]

/-- The site's interpretation: each value is measurable because it is pure. -/
theorem siteReading (massPure : Pure mass) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.list .nat) environment) (.list .nat) (site n i θ d mass) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .list .nat)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (deleted_admitted n i))
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .index [n + 1])
      (Distributions.Categorical.Call.callInterpretation (n + 1)
        (environment := FirstOrderContext.cons (.list .nat)
          (FirstOrderContext.cons (.list .nat) environment))
        ⟨weights_admitted n i θ d mass massPure,
          Meaning.Measurable.Evidence.valueMeasurable _ _ _ _⟩)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (reseated_admitted n i)))

/-- A key's mass under a labelling is the mass Val's evaluation there. -/
theorem keyMass_eval (c : Likelihood.KeyCertificate context (n + 1) result) (massPure : Pure c.mass)
    (raw : Env base context) (keys : Fin (n + 1) → Nat) (key : Nat) :
    c.keyMass (ofAtomicEnvironmentHom environment raw) keys key =
      c.mass.eval base massPure (key, (fun index => keys index.1), raw) :=
  Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (FirstOrderContext.cons .nat (FirstOrderContext.cons (.tensor [n + 1] .nat) environment))
    (.real .nonneg) c.mass massPure c.massS (key, (fun index => keys index.1), raw)

/-- At a partition of the others, the weights are the item's weights at the
slots: past the table count the seat factor is zero, and below it the away
label `n + 1` and the table count plus one name the same block, none. -/
theorem weights_lanes (c : Likelihood.KeyCertificate context (n + 1) result)
    (massPure : Pure c.mass) (pure : Pure (weights n i θ d c.mass)) (raw : Env base context)
    {w : List Nat} (valid : Valid w) (length : w.length = n) (z : List Nat) :
    (weights n i θ d c.mass).eval base pure (listOf w, listOf z, raw) =
      Step.lanes c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
        (Dedekind.selection.ofRat d) i w := by
  funext lane
  simp only [weights, phrase_eval]
  rw [laneWeight_eval n i θ d c.mass massPure _ lane w z raw valid]
  unfold Step.lanes Target.seat Likelihood.KeyCertificate.predictive
  by_cases beyond : Probability.Measure.Exchangeable.PitmanYor.tables w < lane.1.val
  · have zero : NNReal.ofReal
          (seatFactor (Dedekind.selection.ofRat θ) (Dedekind.selection.ofRat d) w lane.1.val) =
        NNReal.zero :=
      (congrArg NNReal.ofReal
          ((Step.seatFactor_beyond _ _ w beyond).trans Probability.Real.Grind.zero_eq.symm)).trans
        NNReal.ofReal_zero
    rw [zero, NNReal.zero_mul, NNReal.zero_mul]
  · have bound := valid.tables_le_length
    have same :=
      c.keyMass_congr (ofAtomicEnvironmentHom environment raw)
        (first := Likelihood.KeyCertificate.keysAt i w (n + 1))
        (second := Likelihood.KeyCertificate.keysAt i w (Likelihood.KeyCertificate.away w))
        (firstKey := lane.1.val) (secondKey := lane.1.val) fun item => by
          unfold Likelihood.KeyCertificate.keysAt Likelihood.KeyCertificate.away
          split
          · omega
          · exact Iff.rfl
    refine congrArg (NNReal.mul _) (congr (congrArg NNReal.div ?_) ?_)
    · rw [← Likelihood.KeyCertificate.labelsOf_insertIdx i length,
        keyMass_eval environment n c massPure]
      rfl
    · rw [← same, ← Likelihood.KeyCertificate.labelsOf_insertIdx i length,
        keyMass_eval environment n c massPure]
      rfl

/-- Labels embed measurably in the declared list carrier. -/
theorem listOf_measurable : MeasurableMap Target.Labels (FirstOrder.list .nat).space listOf :=
  positions_map_measurable _ _

/-- At a partition, the site's law is `siteMove`, carried into the declared
list carrier. -/
@[trust_claim] theorem site_kernel (c : Likelihood.KeyCertificate context (n + 1) result)
    (massPure : Pure c.mass) (raw : Env base context) {z : List Nat}
    (member : z ∈ Target.partitions (n + 1)) :
    (siteReading environment n i θ d c.mass massPure).kernel (listOf z, raw) =
      (Step.siteMove c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
          (Dedekind.selection.ofRat d) i z).map
        listOf (listOf_measurable) := by
  obtain ⟨_, length⟩ := Target.mem_partitions.mp member
  obtain ⟨othersValid, othersLength, _⟩ := siteView_valid i length
  have drawn : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.list .nat) (FirstOrderContext.cons (.list .nat) environment))
      (.list .nat)
      ((Distributions.Categorical.Code.code (n + 1) (weights n i θ d c.mass)).bind
        (Code.ret (reseated n i))) :=
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .index [n + 1])
      (Distributions.Categorical.Call.callInterpretation (n + 1)
        (environment := FirstOrderContext.cons (.list .nat)
          (FirstOrderContext.cons (.list .nat) environment))
        ⟨weights_admitted n i θ d c.mass massPure,
          Meaning.Measurable.Evidence.valueMeasurable _ _ _ _⟩)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (reseated_admitted n i))
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind (.list .nat)
      (deleted_admitted n i) (siteReading environment n i θ d c.mass massPure) drawn
      (listOf z, raw)).trans
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.index [n + 1])
        (reseated_admitted n i) drawn
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (reseated_admitted n i)) _
        (MeasurableMap.from_discrete _ _)).trans
      ?_)
  unfold Step.siteMove
  rw [Measure.map_comp]
  refine map_eq _ _ _ (MeasurableMap.from_discrete _ _) ?_ fun lane => ?_
  · rw [Distributions.Categorical.Call.call_law (n + 1)
        (environment := FirstOrderContext.cons (.list .nat)
          (FirstOrderContext.cons (.list .nat) environment))
        ⟨weights_admitted n i θ d c.mass massPure,
          Meaning.Measurable.Evidence.valueMeasurable _ _ _ _⟩
        _]
    refine congrArg (laneDraw (n + 1)).toFun ?_
    rw [deleted_eval n i _ z raw length]
    exact weights_lanes environment n i θ d c massPure _ raw othersValid othersLength z
  · show (reseated n i).eval base _
        (lane, (deleted n i).eval base _ (listOf z, raw), listOf z, raw) =
      listOf (insertCanon i.val (deleteCanon i z) lane.1.val)
    rw [deleted_eval n i _ z raw length]
    exact reseated_eval n i _ lane _ z raw othersLength
  all_goals first
    | exact Meaning.Measurable.Evidence.valueMeasurable _ _ _ _
    | exact MeasurableMap.from_discrete _ _

/-- A kernel over the declared labels and the environment, at one raw
environment, read on plain label lists: labels enter through `listOf` and leave
through the list carrier's decoding. -/
noncomputable def slice
    (kernel : Kernel (FirstOrderContext.cons (.list .nat) environment).space
      (FirstOrder.list .nat).space)
    (raw : Env base context) : Kernel Target.Labels Target.Labels :=
  (kernel.precomp (fun z => (listOf z, raw))
      (Space.pair_measurable listOf_measurable
        (MeasurableMap.constant Target.Labels environment.space raw))).map
    (Surface.Derived.ListLaw.denoteDecode base .nat) (FirstOrder.list_decode_measurable .nat)

/-- Decoding a declared list built from labels gives the labels back. -/
theorem decode_listOf (z : List Nat) :
    Surface.Derived.ListLaw.denoteDecode base .nat (listOf z) = z :=
  Surface.Derived.ListLaw.denoteDecode_encode base .nat z

/-- Encoding a decoded declared list gives the list back. -/
theorem listOf_decode (labels : (Ty.list .nat).denote base) :
    listOf (Surface.Derived.ListLaw.denoteDecode base .nat labels) = labels :=
  Surface.Derived.ListLaw.denoteEncode_decode base .nat labels

/-- Each site keeps the collapsed posterior, in the infinite-block regime. -/
@[trust_claim] theorem site_invariant (c : Likelihood.KeyCertificate context (n + 1) result)
    (massPure : Pure c.mass)
    (regime : 0 ≤ Dedekind.selection.ofRat d ∧
      Dedekind.selection.ofRat d < 1 ∧
      -Dedekind.selection.ofRat d < Dedekind.selection.ofRat θ)
    (raw : Env base context) :
    KernelInvariant
      (Target.target c (ofAtomicEnvironmentHom environment raw) (Dedekind.selection.ofRat θ)
        (Dedekind.selection.ofRat d))
      (slice environment (siteReading environment n i θ d c.mass massPure).kernel raw) :=
  Step.agree_invariant c _ _ _ regime i _ fun z member => by
    show ((siteReading environment n i θ d c.mass massPure).kernel (listOf z, raw)).map _ _ = _
    rw [site_kernel environment n i θ d c massPure raw member, Measure.map_comp]
    refine Eq.trans ?_ (Measure.map_id _)
    congr 1
    funext labels
    exact decode_listOf labels

end Law

end Examples.Studies.CollapsedGibbs.Church
