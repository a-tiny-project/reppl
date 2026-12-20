module

public import Probability.Measure.Stick.Eppf
public import Probability.Measure.Stick.Atoms
public import Probability.Measure.Additive.Sum
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
public import Probability.Measure.Integral.Density.Atoms
public import Probability.Measure.Configuration.Orbit

@[expose] public section

set_option autoImplicit false

attribute [local instance] Classical.propDecidable

namespace Probability.Measure.Stick

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Exchangeable.PitmanYor
open scoped Probability.Real.Grind

variable {α : Type} {space : Space α}

noncomputable def historySum : Nat → (List Nat → Measure (Space.discrete (List Nat))) →
    Measure (Space.discrete (List Nat))
  | 0, term => term []
  | count + 1, term => historySum count fun history =>
      Measure.sum fun atom => term (history ++ [atom])

theorem historySum_apply (count : Nat)
    (term : List Nat → Measure (Space.discrete (List Nat))) (region : Set (List Nat)) :
    historySum count term region = overHistories count (fun history => term history region) := by
  induction count generalizing term with
  | zero => rfl
  | succ count induction =>
      simp only [historySum, overHistories, induction]
      apply overHistories_congr
      intro history _
      exact Measure.sum_apply _ trivial

theorem drawMass_measurable (breaks : Break space) (history : List Nat) :
    ENNRealMeasurable (Space.pi fun _ : Nat => space)
      (fun point => drawMass (weight breaks point) history) := by
  induction history with
  | nil => exact ENNRealMeasurable.constant _ _
  | cons atom history induction => exact (weight_measurable breaks atom).mul induction

theorem overHistories_measurable {β : Type} {source : Space β} (count : Nat)
    {term : β → List Nat → ENNReal}
    (measurable : ∀ history, ENNRealMeasurable source (fun point => term point history)) :
    ENNRealMeasurable source (fun point => overHistories count (term point)) := by
  induction count generalizing term with
  | zero => exact measurable []
  | succ count induction =>
      exact induction fun history => ENNRealMeasurable.tsum fun atom => measurable (history ++ [atom])

noncomputable def allocationKernel (breaks : Break space) (count : Nat) :
    Kernel (Space.pi fun _ : Nat => space) (Space.discrete (List Nat)) where
  toFun := fun point => historySum count fun history =>
    Measure.smul (drawMass (weight breaks point) history) (Measure.dirac _ history)
  measurable := by
    intro region _
    have equal : (fun point => historySum count (fun history =>
        Measure.smul (drawMass (weight breaks point) history) (Measure.dirac _ history)) region) =
        (fun point => overHistories count fun history =>
          if region history then drawMass (weight breaks point) history else ENNReal.zero) := by
      funext point
      rw [historySum_apply]
      apply overHistories_congr
      intro history _
      rw [Measure.smul_apply_measurable _ _ trivial]
      by_cases member : region history
      · rw [Measure.dirac_apply_of_mem _ _ trivial member, ENNReal.mul_one, ite_eq_left member]
      · rw [Measure.dirac_apply_of_not_mem _ _ trivial member, ENNReal.mul_zero, ite_eq_right member]
    rw [equal]
    apply overHistories_measurable
    intro history
    by_cases member : region history
    · simpa only [member, ite_true] using drawMass_measurable breaks history
    · simp only [member, ite_false]
      exact ENNRealMeasurable.constant _ _

theorem allocationKernel_apply (breaks : Break space) (count : Nat) (point : Nat → α)
    (region : Set (List Nat)) :
    allocationKernel breaks count point region = overHistories count (fun history =>
      if region history then drawMass (weight breaks point) history else ENNReal.zero) := by
  change historySum count _ region = _
  rw [historySum_apply]
  apply overHistories_congr
  intro history _
  rw [Measure.smul_apply_measurable _ _ trivial]
  by_cases member : region history
  · rw [Measure.dirac_apply_of_mem _ _ trivial member, ENNReal.mul_one, ite_eq_left member]
  · rw [Measure.dirac_apply_of_not_mem _ _ trivial member, ENNReal.mul_zero, ite_eq_right member]

noncomputable def allocation (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) :
    Measure (Space.discrete (List Nat)) := table.bind (allocationKernel breaks count)

theorem allocation_apply (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) (region : Set (List Nat)) :
    allocation breaks table count region = lintegral table (fun point =>
      overHistories count fun history =>
        if region history then drawMass (weight breaks point) history else ENNReal.zero) := by
  unfold allocation
  rw [Measure.bind_apply _ _ trivial]
  apply lintegral_congr
  intro point
  exact allocationKernel_apply breaks count point region

theorem overHistories_drawMass (weights : Nat → ENNReal)
    (total : ENNReal.tsum weights = ENNReal.one) (count : Nat) :
    overHistories count (drawMass weights) = ENNReal.one := by
  induction count with
  | zero => rfl
  | succ count induction =>
      simp only [overHistories, drawMass_snoc, ENNReal.tsum_mul_left, total,
        ENNReal.mul_one, induction]

theorem allocation_probability (breaks : Break space)
    {table : Measure (Space.pi fun _ : Nat => space)} (probability : table.IsProbability)
    (total : table.AEEq (fun point => ENNReal.tsum (weight breaks point)) (fun _ => ENNReal.one))
    (count : Nat) : (allocation breaks table count).IsProbability := by
  constructor
  rw [allocation_apply]
  have equal : table.AEEq (fun point => overHistories count fun history =>
      if Set.univ history then drawMass (weight breaks point) history else ENNReal.zero)
      (fun _ => ENNReal.one) := total.mono fun point sum => by
    calc
      _ = overHistories count (drawMass (weight breaks point)) := by
        apply overHistories_congr
        intro history _
        exact ite_eq_left True.intro
      _ = ENNReal.one := overHistories_drawMass _ sum count
  rw [lintegral_congr_ae equal, lintegral_const, probability.univ_eq_one, ENNReal.one_mul]

theorem allocation_length_complement (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) :
    allocation breaks table count (fun history => history.length ≠ count) = ENNReal.zero := by
  rw [allocation_apply]
  calc
    _ = lintegral table (fun _ => ENNReal.zero) := by
      apply lintegral_congr
      intro point
      calc
        _ = overHistories count (fun _ => ENNReal.zero) := by
          apply overHistories_congr
          intro history length
          exact ite_eq_right (not_not_intro length)
        _ = ENNReal.zero := overHistories_zero count
    _ = ENNReal.zero := lintegral_zero table

theorem allocation_canon_singleton (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) (seating : List Nat) :
    (allocation breaks table count).map canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _)
      (Set.singleton seating) = canonicalMass breaks table count seating := by
  rw [Measure.map_apply _ _ _ trivial, allocation_apply]
  unfold canonicalMass
  apply lintegral_congr
  intro point
  apply overHistories_congr
  intro history _
  by_cases same : canon history = seating <;>
    simp only [Set.preimage, Set.singleton, same, ite_eq_left, ite_eq_right, not_false_eq_true]

theorem overHistories_singleton (count : Nat) (target : List Nat) (term : List Nat → ENNReal) :
    (overHistories count fun history => if history = target then term history else ENNReal.zero) =
      if target.length = count then term target else ENNReal.zero := by
  induction count generalizing target term with
  | zero =>
      cases target with
      | nil => simp only [overHistories, List.length_nil, ↓reduceIte]
      | cons atom target => simp [overHistories]
  | succ count induction =>
      rcases List.eq_nil_or_concat target with rfl | ⟨target, atom, rfl⟩
      ·
        simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
        calc
          _ = overHistories (count + 1) (fun _ => ENNReal.zero) := by
            apply overHistories_congr
            intro history length
            apply ite_eq_right
            intro same
            subst history
            simp at length
          _ = ENNReal.zero := overHistories_zero _
      · rw [List.concat_eq_append]
        have inner (history : List Nat) :
            (ENNReal.tsum fun other => if history ++ [other] = target ++ [atom] then
              term (history ++ [other]) else ENNReal.zero) =
            if history = target then term (target ++ [atom]) else ENNReal.zero := by
          by_cases same : history = target
          · subst history
            rw [ite_eq_left rfl,
              ENNReal.tsum_eq_of_at_most_one_nonzero _ atom]
            · exact ite_eq_left rfl
            · intro other different
              apply ite_eq_right
              intro equal
              exact different (List.singleton_inj.mp (List.append_cancel_left equal))
          · rw [ite_eq_right same]
            calc
              _ = ENNReal.tsum (fun _ => ENNReal.zero) := by
                apply ENNReal.tsum_congr
                intro other
                apply ite_eq_right
                intro equal
                exact same (List.append_inj' equal (by simp)).1
              _ = ENNReal.zero := ENNReal.tsum_zero
        simp only [overHistories, inner]
        rw [induction target (fun _ => term (target ++ [atom]))]
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff]

theorem allocation_singleton (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) (history : List Nat) :
    allocation breaks table count (Set.singleton history) =
      if history.length = count then
        lintegral table (fun point => drawMass (weight breaks point) history) else ENNReal.zero := by
  rw [allocation_apply]
  calc
    _ = lintegral table (fun point => if history.length = count then
        drawMass (weight breaks point) history else ENNReal.zero) := by
      apply lintegral_congr
      intro point
      calc
        _ = overHistories count (fun raw =>
            if raw = history then drawMass (weight breaks point) raw else ENNReal.zero) := by
          apply overHistories_congr
          intro raw _
          by_cases same : raw = history <;>
            simp only [Set.singleton, same, ite_eq_left, ite_eq_right, not_false_eq_true]
        _ = _ := overHistories_singleton count history _
    _ = _ := by
      by_cases length : history.length = count
      · simp only [length, ↓reduceIte]
      · simp only [length, ↓reduceIte]
        exact lintegral_zero table

theorem allocation_probability_of_exhausts (breaks : Break space)
    {table : Measure (Space.pi fun _ : Nat => space)} {laws : Nat → Measure space}
    (product : Pi.IsProduct table laws) (exhausts : Exhausts (stickMoment breaks laws))
    (count : Nat) : (allocation breaks table count).IsProbability :=
  allocation_probability breaks product.probability
    (weights_sum_one product breaks (exhausts 0 1 Nat.zero_lt_one)) count

theorem allocation_length (breaks : Break space)
    {table : Measure (Space.pi fun _ : Nat => space)} (probability : table.IsProbability)
    (total : table.AEEq (fun point => ENNReal.tsum (weight breaks point)) (fun _ => ENNReal.one))
    (count : Nat) : allocation breaks table count (fun history => history.length = count) =
      ENNReal.one := by
  rw [allocation_apply]
  calc
    _ = lintegral table (fun point => overHistories count (drawMass (weight breaks point))) := by
      apply lintegral_congr
      intro point
      apply overHistories_congr
      intro history length
      exact ite_eq_left length
    _ = lintegral table (fun _ => ENNReal.one) :=
      lintegral_congr_ae (total.mono fun point sum => overHistories_drawMass _ sum count)
    _ = ENNReal.one := by rw [lintegral_const, probability.univ_eq_one, ENNReal.one_mul]

theorem allocation_canon_support (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) :
    ((allocation breaks table count).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _))
      (fun seating => ¬(Valid seating ∧ seating.length = count)) = ENNReal.zero := by
  rw [Measure.map_apply _ _ _ trivial, allocation_apply]
  calc
    _ = lintegral table (fun _ => ENNReal.zero) := by
      apply lintegral_congr
      intro point
      calc
        _ = overHistories count (fun _ => ENNReal.zero) := by
          apply overHistories_congr
          intro history length
          apply ite_eq_right
          exact not_not_intro ⟨(canon_valid history).1, (canon_length history).trans length⟩
        _ = ENNReal.zero := overHistories_zero count
    _ = ENNReal.zero := lintegral_zero table

noncomputable def pitmanYorPartition (theta discount : selection.Carrier) (count : Nat) :
    Measure (Space.discrete (List Nat)) :=
  (unitCounting Countable.Pair.encodeList).withDensity fun seating =>
    if Valid seating ∧ seating.length = count then ENNReal.ofReal (seatingMass theta discount seating)
    else ENNReal.zero

theorem pitmanYorPartition_singleton (theta discount : selection.Carrier) (count : Nat)
    (seating : List Nat) :
    pitmanYorPartition theta discount count (Set.singleton seating) =
      if Valid seating ∧ seating.length = count then ENNReal.ofReal (seatingMass theta discount seating)
      else ENNReal.zero := by
  unfold pitmanYorPartition
  rw [Measure.withDensity_singleton _ _ trivial,
    unitCounting_singleton Countable.Pair.encodeList_injective, ENNReal.mul_one]

theorem pitmanYorPartition_singleton_eppf {theta discount : selection.Carrier}
    (nonnegative : 0 ≤ discount) (below : discount < 1) (above : -discount < theta)
    (count : Nat) (seating : List Nat) :
    pitmanYorPartition theta discount count (Set.singleton seating) =
      if Valid seating ∧ seating.length = count then ENNReal.ofReal (eppf theta discount seating)
      else ENNReal.zero := by
  rw [pitmanYorPartition_singleton]
  by_cases support : Valid seating ∧ seating.length = count
  · rw [ite_eq_left support, ite_eq_left support,
      seating_mass_eq_eppf (Or.inl ⟨nonnegative, below, above⟩) support.1]
  · rw [ite_eq_right support, ite_eq_right support]

theorem allocation_canon_pitmanYor {theta discount : selection.Carrier}
    {table : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct table (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1)
    (above : -discount < theta) (count : Nat) :
    (allocation unitBreak table count).map canon
      (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) =
      pitmanYorPartition theta discount count := by
  apply Measure.ext_of_atoms Countable.Pair.encodeList Countable.Pair.encodeList_injective
    (fun _ => trivial)
  intro seating
  rw [allocation_canon_singleton, pitmanYorPartition_singleton]
  by_cases valid : Valid seating
  · by_cases length : seating.length = count
    · rw [ite_eq_left ⟨valid, length⟩, ← length]
      exact canonicalMass_pitmanYor_seatingMass product nonnegative below above valid
    · rw [ite_eq_right (fun both => length both.2)]
      exact canonicalMass_length unitBreak table length
  · rw [ite_eq_right (fun both => valid both.1)]
    exact canonicalMass_invalid unitBreak table count valid

theorem pitmanYorPartition_probability {theta discount : selection.Carrier}
    {table : Measure (Space.pi fun _ : Nat => Real.borel)}
    (product : Pi.IsProduct table (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1)
    (above : -discount < theta) (count : Nat) :
    (pitmanYorPartition theta discount count).IsProbability := by
  rw [← allocation_canon_pitmanYor product nonnegative below above count]
  exact (allocation_probability_of_exhausts unitBreak product
    (exhausts_pitmanYor product
      (by simpa only [Probability.Real.Grind.zero_eq, Probability.Real.Grind.le_eq] using nonnegative)
      (by simpa only [Probability.Real.Grind.one_eq, Probability.Real.Grind.lt_eq] using below) above) count).map _ _

universe u

variable {β : Type u} {atomSpace : Space β}

theorem allocation_pitmanYor_atoms_scored {theta discount : selection.Carrier}
    {sticks : Measure (Space.pi fun _ : Nat => Real.borel)}
    (stickProduct : Pi.IsProduct sticks (pitmanYorLaws theta discount))
    (nonnegative : 0 ≤ discount) (below : discount < 1)
    (above : -discount < theta)
    {atoms : Measure (Space.pi fun _ : Nat => atomSpace)} {base : Measure atomSpace}
    (atomProduct : Pi.IsProduct atoms (fun _ => base)) (count : Nat)
    {score : List Nat → List β → ENNReal}
    (measurable : ∀ seating, ENNRealMeasurable (Space.list atomSpace) (score seating)) :
    (allocation unitBreak sticks count).bind
        (rawHistoryAtoms atoms (fun history => score (canon history))) =
      (pitmanYorPartition theta discount count).bind (partitionAtoms atoms score) := by
  rw [canonical_atoms_scored atomProduct _ measurable,
    allocation_canon_pitmanYor stickProduct nonnegative below above]

end Probability.Measure.Stick
