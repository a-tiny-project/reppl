module

public import Probability.Measure.Exchangeable.CopyUrn.Nested

@[expose] public section

/-! The marked urn. Each index draws a pointer uniform on the indices up to itself and a coin
showing with chance `δ`. A pointer at the index itself opens a table. A pointer at the first item
of a table opens a new table when the coin shows, and otherwise joins that table. Any other
pointer joins its item's table. The marks of Peekaboo's `urn a d` are the first items, with
`δ = d / 4`.

The weights the earlier items give a new seat are `count - δ` at each open table and `δ` per
table at the next one (`sumBelow_seatWeight`). With the pointer's own mass at the next table,
that is the Pitman–Yor seat factor at discount `δ` and concentration one (`markedStep_mass`).
So the seating of the first items has the Pitman–Yor partition law (`marked_law`). -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.CopyUrn

open Probability.Real Probability.Measure Probability.Measure.Kernel
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

section Marked

/-- The draws of the marked urn: at each index a pointer and a coin. -/
abbrev MarkedDraws : Space (Nat → Nat × Bool) := Space.pi fun _ : Nat => Space.discrete (Nat × Bool)

/-- Whether an item is the first at its table. -/
def opens (z : List Nat) (j : Nat) : Bool := decide (z.idxOf (z.getD j 0) = j)

/-- An earlier item's seat for a new one: a table's first item sends it to `t` when the coin
shows, and any other item seats it at its own table. -/
def seatAt (t : Nat) (z : List Nat) (j : Nat) (coin : Bool) : Nat :=
  if opens z j && coin then t else z.getD j 0

/-- One marked seat: a pointer past the seating opens a table, a pointer at a table's first item
opens one when the coin shows, and any other pointer joins its item's table. -/
def markedStep (z : List Nat) (draw : Nat × Bool) : Nat :=
  if draw.1 < z.length then seatAt (tables z) z draw.1 draw.2 else tables z

/-- The seating of the first `n` items of the marked urn. -/
def markedSeating (a : Nat → Nat × Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => markedSeating a n ++ [markedStep (markedSeating a n) (a n)]

theorem length_markedSeating (a : Nat → Nat × Bool) : ∀ n, (markedSeating a n).length = n
  | 0 => rfl
  | n + 1 => by
      show (markedSeating a n ++ _).length = n + 1
      rw [List.length_append, length_markedSeating a n]
      rfl

theorem markedSeating_replace (a : Nat → Nat × Bool) (N : Nat) (c : Nat × Bool) :
    ∀ n, n ≤ N → markedSeating (Pi.replace a N c) n = markedSeating a n
  | 0, _ => rfl
  | n + 1, below => by
      show markedSeating _ n ++ [markedStep (markedSeating _ n) (Pi.replace a N c n)] =
        markedSeating a n ++ [markedStep (markedSeating a n) (a n)]
      rw [markedSeating_replace a N c n (by omega), Pi.replace_other _ _ (by omega : n ≠ N)]

/-- The marked urn's draw at index `n`: a pointer uniform on `0..n` and an independent coin
showing with chance `δ`. -/
noncomputable def markedDraw (δ : selection.Carrier) (n : Nat) :
    Measure (Space.discrete (Nat × Bool)) :=
  Measure.add
    (Measure.smul (ENNReal.ofReal δ)
      ((urnPointer 1 n).map (fun j => (j, true)) (MeasurableMap.from_discrete _ _)))
    (Measure.smul (ENNReal.ofReal (1 - δ))
      ((urnPointer 1 n).map (fun j => (j, false)) (MeasurableMap.from_discrete _ _)))

theorem lintegral_markedDraw (δ : selection.Carrier) (n : Nat) (function : Nat × Bool → ENNReal) :
    lintegral (markedDraw δ n) function =
      ENNReal.add
        (ENNReal.mul (ENNReal.ofReal δ) (lintegral (urnPointer 1 n) fun j => function (j, true)))
        (ENNReal.mul (ENNReal.ofReal (1 - δ))
          (lintegral (urnPointer 1 n) fun j => function (j, false))) := by
  rw [markedDraw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map _ _ _ (ENNRealMeasurable.from_discrete _),
    lintegral_map _ _ _ (ENNRealMeasurable.from_discrete _)]
  all_goals exact MeasurableMap.from_discrete _ _

theorem sumBelow_congr {left right : Nat → selection.Carrier} :
    ∀ count, (∀ j, j < count → left j = right j) → sumBelow left count = sumBelow right count
  | 0, _ => rfl
  | count + 1, equal => by
      show sumBelow left count + left count = sumBelow right count + right count
      rw [sumBelow_congr count fun j below => equal j (Nat.lt_succ_of_lt below),
        equal count (Nat.lt_succ_self count)]

theorem idxOf_snoc_of_mem {z : List Nat} {v : Nat} (y : Nat) (member : v ∈ z) :
    (z ++ [y]).idxOf v = z.idxOf v := by
  simp [List.idxOf_append, member]

theorem idxOf_snoc_of_not_mem {z : List Nat} {y : Nat} (absent : y ∉ z) :
    (z ++ [y]).idxOf y = z.length := by
  simp [List.idxOf_append, absent]

theorem seatAt_snoc {t : Nat} {z : List Nat} (y : Nat) {j : Nat} (below : j < z.length)
    (coin : Bool) : seatAt t (z ++ [y]) j coin = seatAt t z j coin := by
  have read : (z ++ [y]).getD j 0 = z.getD j 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left below]
  have member : z.getD j 0 ∈ z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]
    exact List.getElem_mem below
  unfold seatAt opens
  rw [read, idxOf_snoc_of_mem y member]

theorem seatAt_last {t : Nat} {z : List Nat} (y : Nat) (coin : Bool) :
    seatAt t (z ++ [y]) z.length coin = if y ∉ z ∧ coin = true then t else y := by
  have read : (z ++ [y]).getD z.length 0 = y := by simp [List.getD_eq_getElem?_getD]
  unfold seatAt opens
  rw [read]
  by_cases absent : y ∈ z
  · have position : (z ++ [y]).idxOf y ≠ z.length := by
      rw [idxOf_snoc_of_mem y absent]
      exact Nat.ne_of_lt (List.idxOf_lt_length_of_mem absent)
    simp [position, absent]
  · simp [idxOf_snoc_of_not_mem absent, absent]

/-- The weight the earlier items give a new item's seat at `x`: `δ` times the coin-up seat and
`1 - δ` times the item's own table. -/
noncomputable def seatWeight (δ : selection.Carrier) (t : Nat) (z : List Nat) (x : Nat) (j : Nat) :
    selection.Carrier :=
  δ * (if seatAt t z j true = x then 1 else 0) + (1 - δ) * (if seatAt t z j false = x then 1 else 0)

/-- Over a valid seating the earlier items send `count x - δ` to an open table `x`, and `δ`
per table to `t`. -/
theorem sumBelow_seatWeight (δ : selection.Carrier) (t x : Nat) {z : List Nat} (valid : Valid z) :
    sumBelow (seatWeight δ t z x) z.length =
      ((z.count x : Nat) : selection.Carrier) - δ * (if x ∈ z then 1 else 0) +
        δ * ((tables z : Nat) : selection.Carrier) * (if x = t then 1 else 0) := by
  induction valid with
  | nil =>
      show (0 : selection.Carrier) = _
      simp [tables]
      grind
  | @snoc z y valid bound induction =>
      rw [List.length_append, List.length_singleton]
      show sumBelow (seatWeight δ t (z ++ [y]) x) z.length + seatWeight δ t (z ++ [y]) x z.length = _
      rw [sumBelow_congr (right := seatWeight δ t z x) z.length fun j below => by
        unfold seatWeight
        rw [seatAt_snoc y below, seatAt_snoc y below], induction]
      unfold seatWeight
      rw [seatAt_last, seatAt_last, List.count_append, tables_snoc]
      have opened : y ∈ z ↔ y < tables z :=
        ⟨fun member => valid.label_lt y member,
          fun below => List.count_pos_iff.mp (valid.count_pos y below)⟩
      by_cases member : y ∈ z
      · have below := opened.mp member
        have same : max (tables z) (y + 1) = tables z := by omega
        rw [same]
        by_cases hx : x = y
        · subst hx
          simp [member]
          grind
        · have hy : ¬ y = x := fun e => hx e.symm
          simp [member, hx, hy]
          grind
      · have equal : y = tables z := by have := mt opened.mpr member; omega
        have grown : max (tables z) (y + 1) = tables z + 1 := by omega
        rw [grown]
        by_cases hx : x = y
        · subst hx
          simp [member]
          by_cases ht : x = t <;> simp [ht] <;> grind
        · have hy : ¬ y = x := fun e => hx e.symm
          simp [member, hx, hy]
          by_cases ht : x = t <;> simp [ht] <;> grind

end Marked

section MarkedLaw

theorem seatingDraw_measurable
    (set : Set (List Nat × (Nat × Bool))) :
    (Space.product (Space.discrete (List Nat)) (Space.discrete (Nat × Bool))).Measurable set := by
  refine measurable_of_countable (fun pair : List Nat × (Nat × Bool) =>
    Probability.Countable.Pair.encode (Probability.Countable.Pair.encodeList pair.1,
      Probability.Countable.Pair.encode (pair.2.1, if pair.2.2 then 1 else 0))) ?_ ?_ set
  · intro first second equal
    have outer := Prod.mk.inj (Probability.Countable.Pair.encode_injective equal)
    have inner := Prod.mk.inj (Probability.Countable.Pair.encode_injective outer.2)
    have coin : first.2.2 = second.2.2 := by
      have := inner.2
      cases h : first.2.2 <;> cases h' : second.2.2 <;> simp_all
    exact Prod.ext (Probability.Countable.Pair.encodeList_injective outer.1) (Prod.ext inner.1 coin)
  · intro pair
    have equal : Set.singleton pair =
        Set.product (Set.singleton pair.1) (Set.singleton pair.2) := by
      apply Set.ext
      intro other
      constructor
      · intro same
        change other = pair at same
        subst same
        exact ⟨rfl, rfl⟩
      · intro member
        exact Prod.ext member.1 member.2
    rw [equal]
    exact Space.product_set_measurable _ _ True.intro True.intro

theorem markedSeating_measurable :
    ∀ n, MeasurableMap MarkedDraws (Space.discrete (List Nat)) (fun a => markedSeating a n)
  | 0 => MeasurableMap.constant _ _ []
  | n + 1 => by
      rename_i target
      exact fun _ => Space.pair_measurable (markedSeating_measurable n)
        (Space.coordinate_measurable (fun _ : Nat => Space.discrete (Nat × Bool)) n)
        (seatingDraw_measurable
          (fun pair : List Nat × (Nat × Bool) => target (pair.1 ++ [markedStep pair.1 pair.2])))

theorem seatDraw_measurable (n : Nat) (set : Set (List Nat × (Nat × Bool))) :
    MarkedDraws.Measurable (fun a => set (markedSeating a n, a n)) :=
  Space.pair_measurable (markedSeating_measurable n)
    (Space.coordinate_measurable (fun _ : Nat => Space.discrete (Nat × Bool)) n)
    (seatingDraw_measurable set)

theorem indicator_nonnegative (p : Prop) [Decidable p] :
    (0 : selection.Carrier) ≤ (if p then 1 else 0) := by
  by_cases held : p
  · rw [ite_eq_left held]; grind
  · rw [ite_eq_right held]; grind

/-- The pointer's integral of a nonnegative sequence is its mean over `0..n`. -/
theorem lintegral_urnPointer_one (n : Nat) {values : Nat → selection.Carrier}
    (nonnegative : ∀ j, 0 ≤ values j) :
    lintegral (urnPointer 1 n) (fun j => ENNReal.ofReal (values j)) =
      ENNReal.ofReal ((sumBelow values n + values n) / (((n : Nat) : selection.Carrier) + 1)) := by
  have positive : (0 : selection.Carrier) < 1 := by grind
  have share := share_nonnegative positive n (numerator := 1) (by grind)
  have term : ∀ j, 0 ≤ 1 / (((n : Nat) : selection.Carrier) + 1) * values j := fun j =>
    product_nonnegative share (nonnegative j)
  rw [lintegral_urnPointer, partialSum_congr_below n fun j _ => ofReal_mul' share (nonnegative j),
    partialSum_ofReal term, ofReal_mul' share (nonnegative n),
    ofReal_add' (sumBelow_nonnegative term n) (term n), sumBelow_mul_left]
  congr 1
  have := natCast_nonnegative n
  have nonzero : ((n : Nat) : selection.Carrier) + 1 ≠ 0 := by grind
  grind

/-- A marked seat lands at `x` with the Pitman–Yor seat factor at discount `δ` and
concentration one. -/
theorem markedStep_mass {δ : selection.Carrier} (regime : 0 ≤ δ ∧ δ < 1) {z : List Nat}
    (valid : Valid z) {x : Nat} (bound : x ≤ tables z) :
    lintegral (markedDraw δ z.length)
        (fun draw => ENNReal.ofReal (if markedStep z draw = x then 1 else 0)) =
      ENNReal.ofReal (seatFactor 1 δ z x) := by
  have coinUp : 0 ≤ δ := regime.1
  have coinDown : 0 ≤ 1 - δ := by grind
  rw [lintegral_markedDraw, lintegral_urnPointer_one z.length fun _ => indicator_nonnegative _,
    lintegral_urnPointer_one z.length fun _ => indicator_nonnegative _]
  have mean : ∀ coin : Bool, 0 ≤ (sumBelow (fun j => if markedStep z (j, coin) = x then 1 else 0)
      z.length + (if markedStep z (z.length, coin) = x then 1 else 0)) /
        (((z.length : Nat) : selection.Carrier) + 1) := fun coin =>
    share_nonnegative (by grind : (0 : selection.Carrier) < 1) z.length
      (by have := sumBelow_nonnegative (fun j => indicator_nonnegative
            (markedStep z (j, coin) = x)) z.length
          have := indicator_nonnegative (markedStep z (z.length, coin) = x)
          grind)
  rw [ofReal_mul' coinUp (mean true), ofReal_mul' coinDown (mean false),
    ofReal_add' (product_nonnegative coinUp (mean true)) (product_nonnegative coinDown (mean false))]
  congr 1
  have last : ∀ coin, markedStep z (z.length, coin) = tables z := fun coin => by
    unfold markedStep
    rw [ite_eq_right (Nat.lt_irrefl _)]
  have earlier : ∀ coin, sumBelow (fun j => if markedStep z (j, coin) = x then 1 else 0) z.length =
      sumBelow (fun j => if seatAt (tables z) z j coin = x then 1 else 0) z.length := fun coin =>
    sumBelow_congr z.length fun j below => by
      show (if markedStep z (j, coin) = x then (1 : selection.Carrier) else 0) = _
      unfold markedStep
      rw [ite_eq_left below]
  have combined := sumBelow_seatWeight δ (tables z) x valid
  unfold seatWeight at combined
  rw [sumBelow_add, sumBelow_mul_left, sumBelow_mul_left] at combined
  rw [last, last, earlier, earlier]
  have := natCast_nonnegative z.length
  have nonzero : ((z.length : Nat) : selection.Carrier) + 1 ≠ 0 := by grind
  unfold seatFactor
  by_cases empty : z = []
  · subst empty
    have zero : x = 0 := by simpa [tables] using bound
    subst zero
    simp [tables] at combined ⊢
    grind
  · rw [ite_eq_right empty]
    by_cases open_ : x < tables z
    · have member : x ∈ z := List.count_pos_iff.mp (valid.count_pos x open_)
      have other : ¬ tables z = x := by omega
      have other' : ¬ x = tables z := by omega
      rw [ite_eq_left open_]
      simp only [member, other, other', ↓reduceIte] at combined ⊢
      grind
    · have same : x = tables z := by omega
      have absent : x ∉ z := fun member => Nat.lt_irrefl _ (same ▸ valid.label_lt x member)
      rw [ite_eq_right open_, ite_eq_left same]
      simp only [same, ↓reduceIte] at combined ⊢
      rw [valid.count_eq_zero (Nat.le_refl _)] at combined
      grind

/-- The marked urn's seating of its first items has the Pitman–Yor partition law at discount
`δ` and concentration one. -/
theorem marked_law {δ : selection.Carrier} (regime : 0 ≤ δ ∧ δ < 1) {draws : Measure MarkedDraws}
    (product : Pi.IsProduct draws (markedDraw δ)) {z : List Nat} (valid : Valid z) :
    draws (fun a => markedSeating a z.length = z) = ENNReal.ofReal (eppf 1 δ z) := by
  have params : AdmissiblePY 1 δ := Or.inl ⟨regime.1, regime.2, by grind⟩
  induction valid with
  | nil =>
      have whole : (fun a : Nat → Nat × Bool => markedSeating a ([] : List Nat).length = []) =
          Set.univ := funext fun _ => propext ⟨fun _ => trivial, fun _ => rfl⟩
      rw [whole, product.probability.univ_eq_one]
      unfold eppf
      rw [ite_eq_left rfl, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one]
  | @snoc z x valid bound induction =>
      have event : (fun a => markedSeating a (z ++ [x]).length = z ++ [x]) =
          fun a => markedSeating a z.length = z ∧ markedStep z (a z.length) = x := by
        funext a
        apply propext
        rw [List.length_append, List.length_singleton]
        show markedSeating a z.length ++ [markedStep (markedSeating a z.length) (a z.length)] =
          z ++ [x] ↔ _
        constructor
        · intro equal
          obtain ⟨left, right⟩ := List.append_inj' equal rfl
          rw [left] at right
          exact ⟨left, List.singleton_inj.mp right⟩
        · rintro ⟨left, right⟩
          rw [left, right]
      rw [event]
      let Seat : Nat × Bool → Set (Nat → Nat × Bool) := fun c a =>
        markedSeating a z.length = z ∧ markedStep z c = x
      have seatMeasurable : ∀ c, MarkedDraws.Measurable (Seat c) := fun c =>
        markedSeating_measurable z.length (set := fun l => l = z ∧ markedStep z c = x) True.intro
      have readMeasurable : MarkedDraws.Measurable (fun a => Seat (a z.length) a) :=
        seatDraw_measurable z.length (fun pair => pair.1 = z ∧ markedStep z pair.2 = x)
      show draws (fun a => Seat (a z.length) a) = _
      rw [measure_eq_indicator draws readMeasurable]
      let F : (Nat → Nat × Bool) → ENNReal :=
        ennrealIndicator (fun a => Seat (a z.length) a) fun _ => ENNReal.one
      have FMeasurable : ENNRealMeasurable MarkedDraws F :=
        ENNRealMeasurable.indicator readMeasurable (ENNRealMeasurable.constant _ _)
      have selfRead : (ennrealIndicator (fun a => Seat (a z.length) a) fun _ => ENNReal.one) =
          fun a => (fun pair : (Nat × Bool) × (Nat → Nat × Bool) =>
            F (Pi.replace pair.2 z.length pair.1)) (a z.length, a) := by
        funext a
        show F a = F (Pi.replace a z.length (a z.length))
        rw [Pi.replace_self]
      rw [selfRead]
      have read := Pi.IsProduct.lintegral_read product z.length
        (Measure.SFinite.ofFinite product.probability.to_finite)
        (Measure.SFinite.ofFinite (product.law_probability z.length).to_finite)
        (function := fun pair : (Nat × Bool) × (Nat → Nat × Bool) =>
          F (Pi.replace pair.2 z.length pair.1))
        (FMeasurable.comp (MeasurableMap.comp (Pi.replace_measurable z.length)
          (Space.swap_measurable _ _)))
        (fun value point => by
          show F (Pi.replace (Pi.replace point z.length value) z.length value) =
            F (Pi.replace point z.length value)
          rw [replace_replace])
      rw [read]
      have inner : (fun c => lintegral draws fun point => F (Pi.replace point z.length c)) =
          fun c => ENNReal.mul (draws fun a => markedSeating a z.length = z)
            (ENNReal.ofReal (if markedStep z c = x then 1 else 0)) := by
        funext c
        rw [show (lintegral draws fun point => F (Pi.replace point z.length c)) = draws (Seat c) by
          rw [measure_eq_indicator draws (seatMeasurable c)]
          apply lintegral_congr
          intro a
          show ennrealIndicator (fun a => Seat (a z.length) a) (fun _ => ENNReal.one)
              (Pi.replace a z.length c) = ennrealIndicator (Seat c) (fun _ => ENNReal.one) a
          have same : Seat ((Pi.replace a z.length c) z.length) (Pi.replace a z.length c) ↔
              Seat c a := by
            rw [Pi.replace_same]
            show (markedSeating (Pi.replace a z.length c) z.length = z ∧ _) ↔
              (markedSeating a z.length = z ∧ _)
            rw [markedSeating_replace a z.length c z.length (Nat.le_refl _)]
          by_cases held : Seat c a
          · rw [ennrealIndicator_of_mem (region := fun a => Seat (a z.length) a) (same.mpr held),
              ennrealIndicator_of_mem held]
          · rw [ennrealIndicator_of_not_mem (region := fun a => Seat (a z.length) a)
              (fun inside => held (same.mp inside)), ennrealIndicator_of_not_mem held]]
        show draws (fun a => markedSeating a z.length = z ∧ markedStep z c = x) = _
        rw [measure_and_const]
        by_cases held : markedStep z c = x
        · rw [ite_eq_left held, ite_eq_left held, ← Probability.Real.Grind.one_eq, ENNReal.ofReal_one,
            ENNReal.mul_one]
        · rw [ite_eq_right held, ite_eq_right held, ofReal_zero', ENNReal.mul_zero]
      rw [inner, lintegral_smul _ _ (ENNRealMeasurable.from_discrete _),
        markedStep_mass regime valid bound, induction,
        ofReal_mul' (eppf_nonnegative params valid) (seatFactor_nonnegative ⟨regime.1, regime.2, by grind⟩ valid x),
        eppf_snoc params valid x bound]

end MarkedLaw

end Probability.Measure.Exchangeable.CopyUrn
