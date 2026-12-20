module
public import Probability.Measure.Stick.PitmanYorExhaust

@[expose] public section

set_option autoImplicit false

/-!
# Rows of sticks

A row of sticks is exhausting when every stick lies in `[0, 1)` and the weights
sum to one (`ExhaustingRow`). Whether the weights sum to one is decided by any
tail of a row that passes on at every stick (`exhausted_of_eventually`), so
overwriting finitely many sticks with values in `[0, 1)` keeps a row exhausting
(`ExhaustingRow.overlay`). A Beta law has no atom (`beta_singleton`), so its
draws lie in `[0, 1)` almost surely (`beta_ae_below_one`).

A table of sticks keyed by a sort and an index, each row Pitman-Yor at its
sort's parameters and every key independent, has almost surely every row
exhausting (`rows_exhausting_ae`). A row is a reindexing of the table
(`Pi.IsProduct.reindex`), so `weights_sum_one_pitmanYor` holds row by row, and
countably many sorts keep it almost sure. The Dirichlet process is discount
zero (`pitmanYorLaws_zero`).
-/

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure.Real Probability.Real.Construction.Dedekind

variable {α : Type} {space : Space α}

theorem tsum_weight_head (breaks : Break space) (table : Nat → α) :
    ENNReal.tsum (weight breaks table) =
      ENNReal.add (breaks.take (table 0))
        (ENNReal.mul (breaks.pass (table 0)) (ENNReal.tsum (weight breaks (tail table)))) := by
  rw [tsum_head, ← ENNReal.tsum_mul_left]
  rfl

theorem exhausted_of_tail (breaks : Break space) (table : Nat → α)
    (exhausted : ENNReal.tsum (weight breaks (tail table)) = ENNReal.one) :
    ENNReal.tsum (weight breaks table) = ENNReal.one := by
  rw [tsum_weight_head, exhausted, ENNReal.mul_one, breaks.total]

theorem tail_exhausted (breaks : Break space) (table : Nat → α)
    (passes : breaks.pass (table 0) ≠ ENNReal.zero)
    (exhausted : ENNReal.tsum (weight breaks table) = ENNReal.one) :
    ENNReal.tsum (weight breaks (tail table)) = ENNReal.one := by
  have split := tsum_weight_head breaks table
  rw [exhausted] at split
  have whole := breaks.total (table 0)
  rw [split] at whole
  have taken := ENNReal.add_left_cancel_of_finite
    (ENNReal.finite_of_le (le_of_add_eq (breaks.total (table 0))) (show ENNReal.Finite ENNReal.one from trivial)) whole
  apply ENNReal.mul_right_cancel_of_finite (factor := breaks.pass (table 0))
    (ENNReal.finite_of_le (pass_le_one breaks (table 0)) (show ENNReal.Finite ENNReal.one from trivial))
    (ENNReal.zero_lt_iff_ne_zero.mpr passes)
  rw [ENNReal.mul_comm, ← taken, ENNReal.one_mul]

/-- Whether a row's weights sum to one is decided by any tail of it, when the
row passes on at every stick: two rows that agree from some index on, the
first passing at every stick, are exhausted together. -/
theorem exhausted_of_eventually (breaks : Break space) {table other : Nat → α} (start : Nat)
    (passes : ∀ index, breaks.pass (table index) ≠ ENNReal.zero)
    (agree : ∀ index, table (index + start) = other (index + start))
    (exhausted : ENNReal.tsum (weight breaks table) = ENNReal.one) :
    ENNReal.tsum (weight breaks other) = ENNReal.one := by
  induction start generalizing table other with
  | zero =>
      have same : table = other := funext agree
      subst same
      exact exhausted
  | succ start induction =>
      exact exhausted_of_tail breaks other
        (induction (table := tail table) (other := tail other) (fun index => passes (index + 1))
          (fun index => agree index) (tail_exhausted breaks table (passes 0) exhausted))

theorem clampValue_lt_one {value : Carrier} (below : lt value one) : lt (clampValue value) one := by
  classical
  unfold clampValue
  by_cases low : le value zero
  · rw [ite_eq_left low]
    exact one_positive
  · rw [ite_eq_right low]
    by_cases high : le one value
    · exact absurd high (not_le_of_lt below)
    · rw [ite_eq_right high]
      exact below

theorem unitBreak_pass_ne_zero {value : Carrier} (below : lt value one) :
    unitBreak.pass value ≠ ENNReal.zero := by
  intro vanishing
  exact not_le_of_lt (sub_positive_iff.mpr (clampValue_lt_one below))
    (ENNReal.ofReal_eq_zero_iff.mp vanishing)

/-- A row of sticks in `[0, 1)` whose weights sum to one. -/
def ExhaustingRow (row : Nat → Carrier) : Prop :=
  (∀ index, unitSet (row index) ∧ lt (row index) one) ∧
    ENNReal.tsum (weight unitBreak row) = ENNReal.one

/-- Overwriting finitely many sticks of an exhausting row, each with a value in
`[0, 1)`, keeps it exhausting. -/
theorem ExhaustingRow.overlay {row other : Nat → Carrier} (exhausting : ExhaustingRow row)
    (inside : ∀ index, unitSet (other index) ∧ lt (other index) one) (start : Nat)
    (agree : ∀ index, row (index + start) = other (index + start)) : ExhaustingRow other :=
  ⟨inside, exhausted_of_eventually unitBreak start
    (fun index => unitBreak_pass_ne_zero (exhausting.1 index).2) agree exhausting.2⟩

theorem beta_singleton {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (point : Carrier) :
    Analysis.Beta.law first second (Set.singleton point) = ENNReal.zero := by
  rw [Analysis.Beta.law_eq_withDensity firstPositive secondPositive,
    Measure.withDensity_apply _ _ (measurable_singleton point)]
  have null : (volume.restrict (Set.singleton point)).AE fun _ => False := by
    change (volume.restrict (Set.singleton point)) (Set.complement fun _ => False) = ENNReal.zero
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    refine ENNReal.le_trans
      ((volume.restrict (Set.singleton point)).mono (right := Set.univ) fun _ _ => trivial) ?_
    rw [Measure.restrict_apply_univ, volume_singleton]
    exact ENNReal.le_refl _
  rw [lintegral_congr_ae (right := fun _ => ENNReal.zero) (null.mono fun _ never => never.elim),
    lintegral_zero]

theorem beta_ae_below_one {first second : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) :
    (Analysis.Beta.law first second).AE fun value => unitSet value ∧ lt value one := by
  have apart : (Analysis.Beta.law first second).AE fun value => value ≠ one := by
    change Analysis.Beta.law first second (Set.complement fun value => value ≠ one) = ENNReal.zero
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    refine ENNReal.le_trans
      ((Analysis.Beta.law first second).mono (right := Set.singleton one) fun value outside => ?_) ?_
    · exact Classical.byContradiction outside
    · rw [beta_singleton firstPositive secondPositive]
      exact ENNReal.le_refl _
  refine (Measure.ae_and_iff.mpr ⟨Analysis.Beta.law_ae_unit firstPositive secondPositive, apart⟩).mono
    fun value held => ⟨held.1, held.1.2, fun above => held.2 (le_antisymm held.1.2 above)⟩

/-- At discount zero the Pitman-Yor sticks are the Dirichlet process's: each
is `Beta(1, theta)`. -/
theorem pitmanYorLaws_zero (theta : Measure.Real.Carrier) (index : Nat) :
    pitmanYorLaws theta zero index = Analysis.Beta.law one theta := by
  unfold pitmanYorLaws
  rw [sub_zero, mul_zero, add_zero]

/-- A table of sticks keyed by a sort and an index, independent across keys,
with each sort's row Pitman-Yor at the sort's own parameters, has almost surely
every row exhausting: in `[0, 1)`, with weights summing to one. -/
theorem rows_exhausting_ae {S : Type} (encode : S → Nat) (injective : Function.Injective encode)
    {table : Measure (Space.pi fun _ : S × Nat => borel)} {theta discount : S → Measure.Real.Carrier}
    (product : Pi.IsProduct table fun key => pitmanYorLaws (theta key.1) (discount key.1) key.2)
    (nonnegative : ∀ sort, le zero (discount sort)) (belowOne : ∀ sort, lt (discount sort) one)
    (admissible : ∀ sort, lt (neg (discount sort)) (theta sort)) :
    table.AE fun point => ∀ sort, ExhaustingRow fun index => point (sort, index) := by
  have row : ∀ sort, table.AE fun point => ExhaustingRow fun index => point (sort, index) := by
    intro sort
    have stick : Pi.IsProduct _ (pitmanYorLaws (theta sort) (discount sort)) :=
      (product.reindex (fun index : Nat => (sort, index))
        (fun _ _ same => (Prod.mk.inj same).2)).congr_laws fun _ => rfl
    have bounded := Measure.ae_all_iff.mpr fun index => by
      have supported := beta_ae_below_one (sub_positive_iff.mpr (belowOne sort))
        (pitmanYor_second_positive (nonnegative sort) (admissible sort) index)
      change (pitmanYorLaws (theta sort) (discount sort) index).AE
        (fun value => unitSet value ∧ lt value one) at supported
      rw [← stick.coordinate index] at supported
      exact Measure.AE.of_map _ _ supported
    have exhausted := weights_sum_one_pitmanYor stick (nonnegative sort) (belowOne sort)
      (admissible sort)
    exact Measure.AE.of_map _ _ (Measure.ae_and_iff.mpr ⟨bounded, exhausted⟩)
  have every : table.AE fun point => ∀ code : Nat, ∀ sort, encode sort = code →
      ExhaustingRow fun index => point (sort, index) :=
    Measure.ae_all_iff.mpr fun code => by
      by_cases named : ∃ sort, encode sort = code
      · obtain ⟨sort, encoded⟩ := named
        exact (row sort).mono fun point holds other (same : encode other = code) =>
          injective (same.trans encoded.symm) ▸ holds
      · exact Measure.ae_of_forall fun point other (same : encode other = code) =>
          (named ⟨other, same⟩).elim
  exact every.mono fun point holds sort => holds (encode sort) sort rfl

end Probability.Measure.Stick
