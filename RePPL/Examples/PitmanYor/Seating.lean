import RePPL.Examples.PitmanYor.Exchange
import RePPL.Examples.PitmanYor.Reader
import RePPL.Ch.Finite.Sound.Categorical
import Problib.Measure.Configuration.Position

/-! # The categorical seating law

The rational table is extracted from the categorical program at every horizon.
Singleton masses identify its law with the EPPF on valid traces of the requested
length. Horizon capacity is explicit: a prefix fits before its next draw.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Finite RePPL.Ch.Semantics Problib.Probability
open Problib.Real Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind Classical
noncomputable section

/-- Append the sampled lane's natural label. -/
def seatAppend (n : Nat) : Val [.index [n + 1], .list .nat] (.list .nat) :=
  HigherOrder.appendAt (.var (.tail .head)) (.tensorIndex (laneLabels n) (.var .head))

/-- One runtime categorical draw at the seating's weights. -/
def categoricalSeatStep (n : Nat) : Code [.list .nat] .prob (.list .nat) :=
  .bind (RePPL.Distributions.Categorical.code (n + 1) (seatWeights n)) (.ret (seatAppend n))

/-- Seat `r` items in a restaurant with capacity `n`. -/
def categoricalSeating (n : Nat) : Nat → Code [] .prob (.list .nat)
  | 0 => .ret .listNil
  | r + 1 => .bind (categoricalSeating n r) (categoricalSeatStep n)

private def primitiveSeatStep (n : Nat) : Code [.list .nat] .prob (.list .nat) :=
  .bind (Code.categorical (seatWeights n)) (.ret (seatAppend n))

private def primitiveSeating (n : Nat) : Nat → Code [] .prob (.list .nat)
  | 0 => .ret .listNil
  | r + 1 => .bind (primitiveSeating n r) (primitiveSeatStep n)

/-- The table of one step, including zero-weight lanes. -/
def seatingStepTable (n : Nat) (z : List Nat) : FiniteMeasure (List Nat) :=
  (laneShares n z).bind fun lane => FiniteMeasure.dirac (z ++ [lane.1.val])

/-- The source's rational table, with all append fibers retained. -/
def seatingTable (n : Nat) : Nat → FiniteMeasure (List Nat)
  | 0 => FiniteMeasure.dirac []
  | r + 1 => (seatingTable n r).bind (seatingStepTable n)

private theorem step_reads (n : Nat) (z : List Nat) :
    RationalOut (primitiveSeatStep n) (z, ()) (seatingStepTable n z) := by
  refine RationalOut.bind (seatDraw_reads n z) fun lane => ?_
  have checks : (check (seatAppend n) rfl (lane, z, ())
      (EnvCert.trusted _)).isSome = true := fold_checks rfl rfl fun _ _ _ _ => rfl
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp checks
  have out := RationalOut.ret (seatAppend n) rfl (lane, z, ())
    (accepts_of_comparisonFree found rfl)
  rw [show (seatAppend n).eval Finite.base rfl (lane, z, ()) = z ++ [lane.1.val] from
    List.foldr_cons_eq_append'] at out
  exact out

private theorem primitive_reads (n : Nat) : ∀ r,
    RationalOut (primitiveSeating n r) () (seatingTable n r)
  | 0 => table?_ret (context := []) .listNil rfl () (by decide +kernel)
  | r + 1 => RationalOut.bind (context := []) (primitive_reads n r) (step_reads n)

private theorem tables_agree (n : Nat) : ∀ r,
    (table? (categoricalSeating n r) () : Option _) = table? (primitiveSeating n r) ()
  | 0 => rfl
  | r + 1 => table?_bind_congr (context := []) () (tables_agree n r)
      (fun input => table?_bind_congr (context := [.list .nat]) (input, ()) (table?_call _ _) (fun _ => rfl) rfl rfl)
      (by cases r <;> rfl) (by cases r <;> rfl)

/-- Extraction and rationality hold for all counts, without a finite fixture. -/
@[trust_claim] theorem categoricalSeating_reads (n r : Nat) :
    RationalOut (categoricalSeating n r) () (seatingTable n r) :=
  (tables_agree n r).trans (primitive_reads n r)

/-- Every categorical seating has a first-order interpretation. -/
noncomputable def categoricalSeating_reading (n : Nat) : (r : Nat) →
    Semantics.Interpretation .nil (.list .nat) (categoricalSeating n r)
  | 0 => .ret .listNil (ValueMeasurable.listNil .nil .nat)
  | r + 1 => .bind (categoricalSeating_reading n r)
      (.bind (RePPL.Distributions.Categorical.callInterpretation (n + 1)
        ((ValueEvidence.build? (.cons (.list .nat) .nil) (.tensor [n + 1] .nnreal)
          (seatWeights n)).reconstruct (by repeat constructor)))
        (.ret (pure := rfl) (seatAppend n)
          ((ValueEvidence.build? (.cons (.index [n + 1]) (.cons (.list .nat) .nil))
            (.list .nat) (seatAppend n)).reconstruct (by repeat constructor)).measurable))

/-- The extracted table represents every interpretation of the source. -/
@[trust_claim] theorem categoricalSeating_law (n r : Nat)
    (reading : Semantics.Interpretation .nil (.list .nat) (categoricalSeating n r)) :
    reading.meaning.kernel () = embedMeasure (.list .nat) (seatingTable n r) :=
  rationalSound reading (categoricalSeating_reads n r)

private theorem weight_denote (n : Nat) (z : List Nat) (lane : Lane n) :
    (NNTerm.ofNNRat (weight n z lane)).denote = weightsAt n z lane := by
  rw [NNTerm.denote_ofNNRat, seatWeights_eval, NNReal.ofReal_ofRat]
  unfold weight
  split <;> rfl

theorem laneTable_total {n : Nat} {z : List Nat} (valid : Valid z)
    (fits : z.length ≤ n) : (laneTable n (weight n z)).total = 1 := by
  apply NNRat.ext
  apply NNReal.ofRat_injective
  have rows : laneRows (n + 1) (fun lane => NNTerm.ofNNRat (weight n z lane)) =
      Table.ofFinite (laneTable n (weight n z)) :=
    congrArg Table.mk (List.map_map
      (g := fun entry : Lane n × NNRat => (entry.1, NNTerm.ofNNRat entry.2))
      (f := fun lane => (lane, weight n z lane)) (l := lanes n)).symm
  have total := laneRows_total (fun lane => NNTerm.ofNNRat (weight n z lane))
  rw [rows, Table.total_ofFinite, NNTerm.denote_ofNNRat] at total
  simp only [weight_denote] at total
  exact total.trans ((seatWeights_total valid fits).trans NNReal.ofRat_one.symm)

/-- Valid-prefix normalization uses the production weight-sum theorem. -/
theorem laneShares_valid {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n) :
    laneShares n z = laneTable n (weight n z) := by
  have total := laneTable_total valid fits
  have nonzero : (laneTable n (weight n z)).total ≠ 0 := by rw [total]; decide
  rw [laneShares, dite_eq_left nonzero]
  have inverse : NNRat.inverse (laneTable n (weight n z)).total nonzero = 1 := by
    apply NNRat.ext
    rw [NNRat.val_inverse, total]
    decide +kernel
  rw [inverse, FiniteMeasure.scale_one]

private theorem integral_rows {α : Type} (μ : FiniteMeasure α) {f g : α → NNRat}
    (same : ∀ row ∈ μ.weights, row.2 ≠ 0 → f row.1 = g row.1) :
    μ.integral f = μ.integral g := by
  obtain ⟨rows⟩ := μ
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      change row.2 * f row.1 + (FiniteMeasure.mk rows).integral f =
        row.2 * g row.1 + (FiniteMeasure.mk rows).integral g
      rw [ih (fun entry member => same entry (List.Mem.tail _ member))]
      by_cases zero : row.2 = 0
      · rw [zero, NNRat.zero_mul, NNRat.zero_mul]
      · rw [same row (List.Mem.head _) zero]

private theorem laneTable_mass (n : Nat) (w : Lane n → NNRat) (a : Lane n) :
    (laneTable n w).mass a = w a := by
  have general : ∀ keys : List (Lane n), keys.Nodup →
      (FiniteMeasure.mk (keys.map fun k => (k, w k))).mass a = if a ∈ keys then w a else 0 := by
    intro keys distinct
    induction keys with
    | nil => rfl
    | cons k keys ih =>
        change (if k = a then w k else 0) +
          (FiniteMeasure.mk (keys.map fun k => (k, w k))).mass a = _
        rw [ih distinct.tail]
        by_cases same : k = a
        · subst k; simp [(List.nodup_cons.mp distinct).1]
        · simp [same, Ne.symm same]
  rw [laneTable, general _ (indexLanes (n + 1)).enumeration.nodup,
    ite_eq_left ((indexLanes (n + 1)).enumeration.complete a)]

private theorem step_snoc (n : Nat) (z w : List Nat) (a : Nat) :
    (seatingStepTable n w).mass (z ++ [a]) =
      if w = z then (laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0)
      else 0 := by
  rw [seatingStepTable, FiniteMeasure.mass_bind]
  by_cases same : w = z
  · subst w
    rw [ite_eq_left rfl]
    apply FiniteMeasure.integral_congr
    intro lane
    rw [FiniteMeasure.mass_dirac]
    simp
  · rw [ite_eq_right same]
    refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
      (FiniteMeasure.integral_zero_function _)
    rw [FiniteMeasure.mass_dirac, ite_eq_right]
    intro equal
    exact same (List.append_inj' equal (by simp)).1

private theorem table_snoc (n r : Nat) (z : List Nat) (a : Nat) :
    (seatingTable n (r + 1)).mass (z ++ [a]) = (seatingTable n r).mass z *
      (laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) := by
  rw [seatingTable, FiniteMeasure.mass_bind]
  simp only [step_snoc]
  calc
    _ = (seatingTable n r).integral (fun w =>
        (laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) *
          (if w = z then 1 else 0)) := by
      apply FiniteMeasure.integral_congr
      intro w
      split <;> simp
    _ = _ := by
      rw [FiniteMeasure.integral_mul_left, ← FiniteMeasure.mass_eq_integral_indicator,
        NNRat.mul_comm]

private theorem laneShares_label {n : Nat} {z : List Nat} (valid : Valid z)
    (fits : z.length ≤ n) (a : Nat) :
    (laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) =
      if bound : a < n + 1 then weight n z (⟨a, bound⟩, ()) else 0 := by
  rw [laneShares_valid valid fits]
  by_cases bound : a < n + 1
  · rw [dite_eq_left bound]
    have equal : ∀ lane : Lane n, lane.1.val = a ↔ lane = (⟨a, bound⟩, ()) := by
      intro lane
      constructor
      · intro same; apply Prod.ext; exact Fin.ext same; cases lane.2; rfl
      · intro same; exact congrArg (fun k : Lane n => k.1.val) same
    simp only [equal]
    rw [← FiniteMeasure.mass_eq_integral_indicator, laneTable_mass]
  · rw [dite_eq_right bound]
    refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
      (FiniteMeasure.integral_zero_function _)
    rw [ite_eq_right (by have := lane.1.isLt; omega)]

private theorem table_nil (n r : Nat) : (seatingTable n (r + 1)).mass [] = 0 := by
  rw [seatingTable, FiniteMeasure.mass_bind]
  refine (FiniteMeasure.integral_congr _ (fun z => ?_)).trans
    (FiniteMeasure.integral_zero_function _)
  rw [seatingStepTable, FiniteMeasure.mass_bind]
  refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
    (FiniteMeasure.integral_zero_function _)
  simp

private theorem snoc_induction {P : List Nat → Prop} (nil : P [])
    (snoc : ∀ z a, P z → P (z ++ [a])) (z : List Nat) : P z := by
  have reverse : ∀ w : List Nat, P w.reverse := by
    intro w
    induction w with
    | nil => exact nil
    | cons a w ih => simpa only [List.reverse_cons] using snoc w.reverse a ih
  simpa only [List.reverse_reverse] using reverse z.reverse

/-- Every nonzero singleton mass is a valid trace of exactly `r` seats. -/
@[trust_claim] theorem seatingTable_support {n r : Nat} (fits : r ≤ n) (z : List Nat)
    (nonzero : (seatingTable n r).mass z ≠ 0) : Valid z ∧ z.length = r := by
  induction r generalizing z with
  | zero =>
      have equal : z = [] := by
        apply Classical.byContradiction
        intro differs
        exact nonzero (by simp [seatingTable, Ne.symm differs])
      subst z
      exact ⟨.nil, rfl⟩
  | succ r ih =>
      induction z using snoc_induction with
      | nil => exact False.elim (nonzero (table_nil n r))
      | snoc z a _ =>
          rw [table_snoc] at nonzero
          have priorMass : (seatingTable n r).mass z ≠ 0 := by
            intro zero; exact nonzero (by rw [zero, NNRat.zero_mul])
          obtain ⟨valid, length⟩ := ih (by omega) z priorMass
          have prefixFits : z.length ≤ n := by omega
          rw [laneShares_label valid prefixFits] at nonzero
          split at nonzero
          next bound =>
            have positive : weight n z (⟨a, bound⟩, ()) ≠ 0 := by
              intro zero; exact nonzero (by rw [zero, NNRat.mul_zero])
            have supported : weightsAt n z (⟨a, bound⟩, ()) ≠ NNReal.zero := by
              rw [← weight_denote]
              intro zero
              apply positive
              apply NNRat.ext
              exact ofRat_injective (congrArg NNReal.toReal zero)
            exact ⟨seatWeights_valid valid _ supported, by simp [length]⟩
          next _ => exact False.elim (nonzero (NNRat.mul_zero _))

private theorem seatingMass_append (z : List Nat) (a : Nat) :
    seatingMass 1 (1 / 2) (z ++ [a]) =
      seatingMass 1 (1 / 2) z * seatFactor 1 (1 / 2) z a := by
  have general : ∀ (start : List Nat × selection.Carrier),
      (z.foldl (fun state a => (state.1 ++ [a], state.2 * seatFactor 1 (1 / 2) state.1 a))
        start).1 = start.1 ++ z := by
    induction z with
    | nil => intro start; simp
    | cons a z ih => intro start; simp only [List.foldl_cons, ih]; simp [List.append_assoc]
  simp only [seatingMass, List.foldl_append, List.foldl_cons, List.foldl_nil, general,
    List.nil_append]

private theorem mass_valid {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n) :
    selection.ofRat ((seatingTable n z.length).mass z).val = seatingMass 1 (1 / 2) z := by
  induction valid with
  | nil => simp [seatingTable, seatingMass, ofRat_one]; rfl
  | @snoc z a valid bound ih =>
      have prefixFits : z.length ≤ n := by simpa using Nat.le_trans (by simp) fits
      have laneBound : a < n + 1 := by have := valid.tables_le_length; omega
      simp only [List.length_append, List.length_singleton]
      rw [table_snoc, laneShares_label valid prefixFits, dite_eq_left laneBound]
      rw [show ((seatingTable n z.length).mass z * weight n z (⟨a, laneBound⟩, ())).val =
        ((seatingTable n z.length).mass z).val * (weight n z (⟨a, laneBound⟩, ())).val from rfl,
        ofRat_mul, ih prefixFits, seatingMass_append]
      congr 1
      exact (congrArg NNReal.toReal (weight_denote n z (⟨a, laneBound⟩, ()))).trans
        (seatWeights_factor valid prefixFits _)

/-- The all-horizon categorical source table has EPPF mass exactly on its
valid, length-`r` support, and zero mass at every other list. -/
@[trust_claim] theorem seatingTable_mass {n r : Nat} (fits : r ≤ n) (z : List Nat) :
    selection.ofRat ((seatingTable n r).mass z).val =
      if Valid z ∧ z.length = r then eppf 1 (1 / 2) z else 0 := by
  classical
  by_cases supported : Valid z ∧ z.length = r
  · rw [ite_eq_left supported, ← supported.2, mass_valid supported.1 (supported.2 ▸ fits)]
    exact seating_mass_eq_eppf appendix_params supported.1
  · rw [ite_eq_right supported]
    have zero : (seatingTable n r).mass z = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact supported (seatingTable_support fits z nonzero)
    rw [zero]
    exact ofRat_zero

/-- Natural seating labels embed identically in the measurable list carrier. -/
theorem seatingTable_measure (n r : Nat) :
    embedMeasure (.list .nat) (seatingTable n r) =
      (seatingTable n r).toMeasure (FirstOrder.list .nat).space := by
  have same : embed (.list .nat) = id := funext fun z => List.map_id z
  rw [embedMeasure, same]
  exact FiniteMeasure.toMeasure_eq_of_equivalent _ (FiniteMeasure.map_id _)

/-- Singleton mass of the interpreted source, including the zero complement. -/
@[trust_claim] theorem categoricalSeating_singleton {n r : Nat} (fits : r ≤ n)
    (reading : Interpretation .nil (.list .nat) (categoricalSeating n r)) (z : List Nat) :
    (reading.meaning.kernel () (Problib.Measure.Set.singleton z)).toReal =
      if Valid z ∧ z.length = r then eppf 1 (1 / 2) z else 0 := by
  have measurable : (FirstOrder.list .nat).space.Measurable
      (Problib.Measure.Set.singleton z) :=
    Problib.Measure.positions_map_measurable (Problib.Measure.Space.discrete (List Nat)) id
      (set := Problib.Measure.Set.singleton z) trivial
  rw [categoricalSeating_law, seatingTable_measure, FiniteMeasure.toMeasure_apply _ _ measurable]
  apply Eq.trans (b := ((seatingTable n r).mass z).toENNReal.toReal)
  · apply congrArg (fun value : NNRat => value.toENNReal.toReal)
    rw [FiniteMeasure.mass_eq_integral_indicator]
    apply FiniteMeasure.integral_congr
    intro value
    by_cases equal : value = z <;> simp [Problib.Measure.Set.singleton, equal]
  · exact seatingTable_mass fits z

/-- The extracted source table is a probability table at every count. -/
@[trust_claim] theorem seatingTable_total (n r : Nat) : (seatingTable n r).total = 1 := by
  apply NNRat.toENNReal_injective
  rw [NNRat.toENNReal_one, ← FiniteMeasure.toMeasure_univ (FirstOrder.list .nat).space]
  have probability := Interpretation.probability (categoricalSeating_reading n r) ()
  rw [categoricalSeating_law, seatingTable_measure] at probability
  exact probability.univ_eq_one

/-- Canonicalization is the identity on the source's nonzero support. -/
@[trust_claim] theorem seatingTable_canon {n r : Nat} (fits : r ≤ n) :
    (seatingTable n r).map canon ≈ₘ seatingTable n r := by
  intro f
  rw [FiniteMeasure.integral_map]
  apply integral_rows
  intro row member nonzero
  have valid := (seatingTable_support fits row.1
    (FiniteMeasure.mass_ne_zero_of_row _ member nonzero)).1
  rw [canon_eq_self valid]

/-- Integrands need agree only on the supported canonical partitions. -/
theorem seatingTable_integral_congr {n r : Nat} (fits : r ≤ n) {f g : List Nat → NNRat}
    (same : ∀ z, Valid z → z.length = r → f z = g z) :
    (seatingTable n r).integral f = (seatingTable n r).integral g := by
  apply integral_rows
  intro row member nonzero
  obtain ⟨valid, length⟩ := seatingTable_support fits row.1
    (FiniteMeasure.mass_ne_zero_of_row _ member nonzero)
  exact same row.1 valid length

/-- Capacity padding has no effect on the law inside the requested horizon. -/
theorem seatingTable_capacity {n m r : Nat} (left : r ≤ n) (right : r ≤ m) :
    seatingTable n r ≈ₘ seatingTable m r := by
  apply FiniteMeasure.Equivalent.of_mass
  intro z
  apply NNRat.ext
  apply ofRat_injective
  rw [seatingTable_mass left, seatingTable_mass right]

end
end RePPL.Examples.PitmanYor
