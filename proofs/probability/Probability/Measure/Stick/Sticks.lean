module

public import Probability.Measure.Stick.Recursion
public import Probability.Measure.Kernel.Pi.Law
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Lebesgue.Zero
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Extended.Limit

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure Probability.Measure.Pi

variable {α : Type} {space : Space α}

structure Break (space : Space α) where
  take : α → ENNReal
  pass : α → ENNReal
  take_measurable : ENNRealMeasurable space take
  pass_measurable : ENNRealMeasurable space pass
  total : ∀ value, ENNReal.add (take value) (pass value) = ENNReal.one

def tail (table : Nat → α) : Nat → α := fun key => table (key + 1)

noncomputable def weight (breaks : Break space) : (Nat → α) → Nat → ENNReal
  | table, 0 => breaks.take (table 0)
  | table, atom + 1 => ENNReal.mul (breaks.pass (table 0)) (weight breaks (tail table) atom)

noncomputable def survival (breaks : Break space) : (Nat → α) → Nat → ENNReal
  | _, 0 => ENNReal.one
  | table, count + 1 => ENNReal.mul (breaks.pass (table 0)) (survival breaks (tail table) count)

theorem le_of_add_eq {left right total : ENNReal} (sum : ENNReal.add left right = total) :
    ENNReal.le left total := by
  have widened := ENNReal.add_le_add_left (ENNReal.zero_le right) left
  rwa [ENNReal.add_zero, sum] at widened

theorem pass_le_one (breaks : Break space) (value : α) :
    ENNReal.le (breaks.pass value) ENNReal.one := by
  have swapped := breaks.total value
  rw [ENNReal.add_comm] at swapped
  exact le_of_add_eq swapped

theorem partialSum_head (values : Nat → ENNReal) (count : Nat) :
    ENNReal.partialSum values (count + 1) =
      ENNReal.add (values 0) (ENNReal.partialSum (fun index => values (index + 1)) count) := by
  have split := ENNReal.partialSum_append values 1 count
  have first : ENNReal.partialSum values 1 = values 0 := by
    simp only [ENNReal.partialSum, ENNReal.zero_add]
  rw [first, Nat.add_comm] at split
  rw [split]
  simp only [Nat.add_comm]

theorem partialSum_add_survival (breaks : Break space) (table : Nat → α) (count : Nat) :
    ENNReal.add (ENNReal.partialSum (weight breaks table) count) (survival breaks table count) =
      ENNReal.one := by
  induction count generalizing table with
  | zero => exact ENNReal.zero_add _
  | succ count induction =>
      rw [partialSum_head]
      simp only [weight, survival]
      rw [ENNReal.partialSum_mul_left, ENNReal.add_assoc, ← ENNReal.mul_add, induction,
        ENNReal.mul_one, breaks.total]

theorem survival_le_one (breaks : Break space) (table : Nat → α) (count : Nat) :
    ENNReal.le (survival breaks table count) ENNReal.one := by
  have swapped := partialSum_add_survival breaks table count
  rw [ENNReal.add_comm] at swapped
  exact le_of_add_eq swapped

theorem tsum_weight_le_one (breaks : Break space) (table : Nat → α) :
    ENNReal.le (ENNReal.tsum (weight breaks table)) ENNReal.one :=
  ENNReal.tsum_le fun count => le_of_add_eq (partialSum_add_survival breaks table count)

theorem survival_zero_of_terminal (breaks : Break space) (point : Nat → α) (terminal : Nat)
    (stop : breaks.pass (point terminal) = ENNReal.zero) :
    survival breaks point (terminal + 1) = ENNReal.zero := by
  induction terminal generalizing point with
  | zero => simp only [survival, stop, ENNReal.zero_mul]
  | succ terminal induction =>
      rw [survival, induction (tail point) stop, ENNReal.mul_zero]

theorem weights_sum_one_of_terminal (breaks : Break space) (point : Nat → α) (terminal : Nat)
    (stop : breaks.pass (point terminal) = ENNReal.zero) :
    ENNReal.tsum (weight breaks point) = ENNReal.one := by
  have full := partialSum_add_survival breaks point (terminal + 1)
  rw [survival_zero_of_terminal breaks point terminal stop, ENNReal.add_zero] at full
  exact ENNReal.le_antisymm (tsum_weight_le_one breaks point)
    (by rw [← full]; exact ENNReal.partialSum_le_tsum (weight breaks point) (terminal + 1))

theorem pow_succ_le_self {value : ENNReal} (atMostOne : ENNReal.le value ENNReal.one)
    (count : Nat) : ENNReal.le (ENNReal.pow value (count + 1)) value := by
  have power := ENNReal.pow_le_pow atMostOne count
  rw [ENNReal.pow_one] at power
  have scaled := ENNReal.mul_le_mul_left power value
  rwa [ENNReal.mul_one] at scaled

theorem assign_le_one {weights : Nat → ENNReal}
    (total : ENNReal.le (ENNReal.tsum weights) ENNReal.one) (sizes : List Nat)
    (positive : ∀ size ∈ sizes, 0 < size) (openAtoms : Nat → Bool) :
    ENNReal.le (assign sizes weights openAtoms) ENNReal.one := by
  induction sizes generalizing openAtoms with
  | nil => exact ENNReal.le_refl _
  | cons size sizes induction =>
      refine ENNReal.le_trans (ENNReal.tsum_le_tsum fun atom => ?_) total
      split
      · obtain ⟨count, rfl⟩ : ∃ count, size = count + 1 :=
          ⟨size - 1, by have := positive size (List.mem_cons_self ..); omega⟩
        have rest := ENNReal.mul_le_mul_left
          (induction (fun size inside => positive size (List.mem_cons_of_mem _ inside))
            (close openAtoms atom)) (ENNReal.pow (weights atom) (count + 1))
        rw [ENNReal.mul_one] at rest
        exact ENNReal.le_trans rest (pow_succ_le_self
          (ENNReal.le_trans (ENNReal.term_le_tsum weights atom) total) count)
      · exact ENNReal.zero_le _

theorem tail_measurable :
    MeasurableMap (Space.pi fun _ : Nat => space) (Space.pi fun _ : Nat => space) tail :=
  Space.pi_reindex (fun _ : Nat => space) (fun key => key + 1)

theorem head_measurable :
    MeasurableMap (Space.pi fun _ : Nat => space) space (fun table : Nat → α => table 0) :=
  Space.coordinate_measurable (fun _ : Nat => space) 0

theorem pow_measurable {β : Type} {source : Space β} {function : β → ENNReal}
    (measurable : ENNRealMeasurable source function) (count : Nat) :
    ENNRealMeasurable source (fun input => ENNReal.pow (function input) count) := by
  induction count with
  | zero => exact ENNRealMeasurable.constant _ _
  | succ count induction => exact measurable.mul induction

theorem weight_measurable (breaks : Break space) (atom : Nat) :
    ENNRealMeasurable (Space.pi fun _ : Nat => space) (fun table => weight breaks table atom) := by
  induction atom with
  | zero => exact breaks.take_measurable.comp head_measurable
  | succ atom induction =>
      exact (breaks.pass_measurable.comp head_measurable).mul (induction.comp tail_measurable)

theorem survival_measurable (breaks : Break space) (count : Nat) :
    ENNRealMeasurable (Space.pi fun _ : Nat => space)
      (fun table => survival breaks table count) := by
  induction count with
  | zero => exact ENNRealMeasurable.constant _ _
  | succ count induction =>
      exact (breaks.pass_measurable.comp head_measurable).mul (induction.comp tail_measurable)

theorem assign_measurable {β : Type} {source : Space β} {weights : β → Nat → ENNReal}
    (measurable : ∀ atom, ENNRealMeasurable source (fun input => weights input atom))
    (sizes : List Nat) (openAtoms : Nat → Bool) :
    ENNRealMeasurable source (fun input => assign sizes (weights input) openAtoms) := by
  induction sizes generalizing openAtoms with
  | nil => exact ENNRealMeasurable.constant _ _
  | cons size sizes induction =>
      refine ENNRealMeasurable.tsum fun atom => ?_
      by_cases held : openAtoms atom = true
      · simp only [held, ite_true]
        exact (pow_measurable (measurable atom) size).mul (induction _)
      · simp only [held, Bool.false_eq_true, ite_false]
        exact ENNRealMeasurable.constant _ _

theorem pickSum_measurable {β : Type} {source : Space β} {term : β → Nat → List Nat → ENNReal}
    (measurable : ∀ chosen rest, ENNRealMeasurable source (fun input => term input chosen rest))
    (sizes : List Nat) :
    ENNRealMeasurable source (fun input => pickSum sizes (term input)) := by
  induction sizes generalizing term with
  | nil => exact ENNRealMeasurable.constant _ _
  | cons size sizes induction =>
      exact (measurable _ _).add (induction fun chosen rest => measurable chosen (size :: rest))

theorem lintegral_pickSum {β : Type} {source : Space β} (measure : Measure source)
    {term : β → Nat → List Nat → ENNReal}
    (measurable : ∀ chosen rest, ENNRealMeasurable source (fun input => term input chosen rest))
    (sizes : List Nat) :
    lintegral measure (fun input => pickSum sizes (term input)) =
      pickSum sizes (fun chosen rest => lintegral measure (fun input => term input chosen rest)) := by
  induction sizes generalizing term with
  | nil => exact (lintegral_zero measure)
  | cons size sizes induction =>
      simp only [pickSum]
      rw [lintegral_add measure (measurable _ _)
        (pickSum_measurable (fun chosen rest => measurable chosen (size :: rest)) sizes),
        induction fun chosen rest => measurable chosen (size :: rest)]

variable {table : Measure (Space.pi fun _ : Nat => space)} {laws : Nat → Measure space}

theorem lintegral_head (product : IsProduct table laws) {first : α → ENNReal}
    {rest : (Nat → α) → ENNReal} (firstMeasurable : ENNRealMeasurable space first)
    (restMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => space) rest) :
    lintegral table (fun point => ENNReal.mul (first (point 0)) (rest (tail point))) =
      ENNReal.mul (lintegral (laws 0) first)
        (lintegral (table.map tail tail_measurable) rest) := by
  have finite : Measure.SFinite (laws 0) :=
    (Measure.SigmaFinite.ofFinite (product.law_probability 0).to_finite).toSFinite
  have integrand : ENNRealMeasurable (Space.pi fun _ : Nat => space)
      (fun point => ENNReal.mul (first (point 0)) (rest (tail point))) :=
    (firstMeasurable.comp head_measurable).mul (restMeasurable.comp tail_measurable)
  have tailReplace (point : Nat → α) (value : α) : tail (replace point 0 value) = tail point := by
    funext key
    exact replace_other point value (Nat.succ_ne_zero key)
  calc
    _ = lintegral ((Measure.prod table (laws 0) finite).map
          (fun pair => replace pair.1 0 pair.2) (replace_measurable 0))
        (fun point => ENNReal.mul (first (point 0)) (rest (tail point))) := by
      rw [product.update 0 finite]
    _ = lintegral (Measure.prod table (laws 0) finite)
        (fun pair => ENNReal.mul (first pair.2) (rest (tail pair.1))) := by
      rw [lintegral_map _ _ _ integrand]
      apply congrArg
      funext pair
      simp only [tailReplace, replace_same]
    _ = lintegral table (fun point =>
          lintegral (laws 0) (fun value => ENNReal.mul (first value) (rest (tail point)))) :=
      lintegral_prod _ _ finite ((firstMeasurable.comp (Space.second_measurable _ _)).mul
        ((restMeasurable.comp tail_measurable).comp (Space.first_measurable _ _)))
    _ = lintegral table (fun point =>
          ENNReal.mul (lintegral (laws 0) first) (rest (tail point))) := by
      apply congrArg
      funext point
      simp only [ENNReal.mul_comm _ (rest (tail point))]
      exact lintegral_smul _ _ firstMeasurable
    _ = _ := by
      rw [lintegral_smul _ _ (restMeasurable.comp tail_measurable),
        lintegral_map _ _ tail_measurable restMeasurable]

noncomputable def stickMoment (breaks : Break space) (laws : Nat → Measure space)
    (start taken passed : Nat) : ENNReal :=
  lintegral (laws start) fun value =>
    ENNReal.mul (ENNReal.pow (breaks.take value) taken) (ENNReal.pow (breaks.pass value) passed)

theorem stick_integrand_measurable (breaks : Break space) (taken passed : Nat) :
    ENNRealMeasurable space (fun value =>
      ENNReal.mul (ENNReal.pow (breaks.take value) taken)
        (ENNReal.pow (breaks.pass value) passed)) :=
  (pow_measurable breaks.take_measurable taken).mul (pow_measurable breaks.pass_measurable passed)

noncomputable def startAt (table : Measure (Space.pi fun _ : Nat => space)) (start : Nat) :
    Measure (Space.pi fun _ : Nat => space) :=
  table.map (fun point key => point (start + key))
    (Space.pi_reindex (fun _ : Nat => space) (fun key => start + key))

theorem startAt_product (product : IsProduct table laws) (start : Nat) :
    IsProduct (startAt table start) (fun key => laws (start + key)) :=
  product.reindex (fun key => start + key) fun _ _ same => Nat.add_left_cancel same

theorem startAt_zero : startAt table 0 = table := by
  have same : (fun (point : Nat → α) key => point (0 + key)) = id := by
    funext point key
    simp
  unfold startAt
  simp only [same]
  exact Measure.map_id _

theorem startAt_tail (start : Nat) :
    (startAt table start).map tail tail_measurable = startAt table (start + 1) := by
  unfold startAt
  rw [Measure.map_comp table (fun point key => point (start + key)) tail
    (Space.pi_reindex (fun _ : Nat => space) (fun key => start + key)) tail_measurable]
  have same : (fun point key => tail (fun index => point (start + index)) key) =
      (fun (point : Nat → α) key => point (start + 1 + key)) := by
    funext point key
    simp only [tail, Nat.add_assoc, Nat.add_comm 1 key]
  exact Measure.map_congr_function table
    (tail_measurable.comp (Space.pi_reindex (fun _ : Nat => space) (fun key => start + key)))
    (Space.pi_reindex (fun _ : Nat => space) (fun key => start + 1 + key)) same

noncomputable def blockMass (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (start : Nat) (sizes : List Nat) : ENNReal :=
  lintegral (startAt table start) fun point => assign sizes (weight breaks point) fun _ => true

theorem assign_weight_measurable (breaks : Break space) (sizes : List Nat) :
    ENNRealMeasurable (Space.pi fun _ : Nat => space)
      (fun point => assign sizes (weight breaks point) fun _ => true) :=
  assign_measurable (weight_measurable breaks) sizes _

theorem assign_weight (breaks : Break space) (point : Nat → α) (sizes : List Nat) :
    assign sizes (weight breaks point) (fun _ => true) =
      ENNReal.add
        (ENNReal.mul (ENNReal.mul (ENNReal.pow (breaks.take (point 0)) 0)
            (ENNReal.pow (breaks.pass (point 0)) sizes.sum))
          (assign sizes (weight breaks (tail point)) fun _ => true))
        (pickSum sizes fun chosen rest =>
          ENNReal.mul (ENNReal.mul (ENNReal.pow (breaks.take (point 0)) chosen)
              (ENNReal.pow (breaks.pass (point 0)) rest.sum))
            (assign rest (weight breaks (tail point)) fun _ => true)) := by
  rw [assign_first sizes (weight breaks point) (fun _ => true) rfl]
  simp only [weight, assign_scale, ENNReal.pow_zero, ENNReal.one_mul, ENNReal.mul_assoc]

theorem blockMass_solves (product : IsProduct table laws) (breaks : Break space) :
    Solves (stickMoment breaks laws) (blockMass breaks table) := by
  intro start sizes _positive
  have here := startAt_product product start
  have split (taken passed : Nat) (rest : List Nat) :
      lintegral (startAt table start) (fun point =>
        ENNReal.mul
          (ENNReal.mul (ENNReal.pow (breaks.take (point 0)) taken)
            (ENNReal.pow (breaks.pass (point 0)) passed))
          (assign rest (weight breaks (tail point)) fun _ => true)) =
        ENNReal.mul (stickMoment breaks laws start taken passed)
          (blockMass breaks table (start + 1) rest) := by
    have factored := lintegral_head here (stick_integrand_measurable breaks taken passed)
      (assign_weight_measurable breaks rest)
    rw [startAt_tail] at factored
    exact factored
  have piece (taken passed : Nat) (rest : List Nat) :
      ENNRealMeasurable (Space.pi fun _ : Nat => space) (fun point =>
        ENNReal.mul
          (ENNReal.mul (ENNReal.pow (breaks.take (point 0)) taken)
            (ENNReal.pow (breaks.pass (point 0)) passed))
          (assign rest (weight breaks (tail point)) fun _ => true)) :=
    ((stick_integrand_measurable breaks taken passed).comp head_measurable).mul
      ((assign_weight_measurable breaks rest).comp tail_measurable)
  unfold blockMass
  rw [congrArg (lintegral (startAt table start))
    (funext fun point => assign_weight breaks point sizes)]
  rw [lintegral_add _ (piece _ _ _)
      (pickSum_measurable (fun chosen rest => piece chosen rest.sum rest) sizes),
    lintegral_pickSum _ (fun chosen rest => piece chosen rest.sum rest), split]
  congr 1
  apply pickSum_congr
  intro chosen rest _
  exact split _ _ _

theorem blockMass_empty (product : IsProduct table laws) (breaks : Break space) (start : Nat) :
    blockMass breaks table start [] = ENNReal.one := by
  have probability := (startAt_product product start).probability
  unfold blockMass
  simp only [assign]
  rw [lintegral_const]
  rw [probability.univ_eq_one, ENNReal.mul_one]

theorem blockMass_le_one (product : IsProduct table laws) (breaks : Break space) (start : Nat)
    (sizes : List Nat) (positive : ∀ size ∈ sizes, 0 < size) :
    ENNReal.le (blockMass breaks table start sizes) ENNReal.one := by
  have probability := (startAt_product product start).probability
  have bound := lintegral_mono (startAt table start)
    (lower := fun point => assign sizes (weight breaks point) fun _ => true)
    (upper := fun _ => ENNReal.one)
    (fun point => assign_le_one (tsum_weight_le_one breaks point) sizes positive _)
  rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one] at bound
  exact bound

theorem lintegral_survival (product : IsProduct table laws) (breaks : Break space) (draws : Nat)
    (count start : Nat) :
    lintegral (startAt table start) (fun point => ENNReal.pow (survival breaks point count) draws) =
      survive (stickMoment breaks laws) draws start count := by
  induction count generalizing start with
  | zero =>
      have probability := (startAt_product product start).probability
      simp only [survival, survive, ENNReal.pow_one]
      rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one]
  | succ count induction =>
      simp only [survival, survive, pow_mul_left]
      have factored := lintegral_head (startAt_product product start)
        (first := fun value => ENNReal.pow (breaks.pass value) draws)
        (rest := fun point => ENNReal.pow (survival breaks point count) draws)
        (pow_measurable breaks.pass_measurable draws)
        (pow_measurable (survival_measurable breaks count) draws)
      rw [startAt_tail, induction] at factored
      rw [factored]
      congr 1
      unfold stickMoment
      simp only [ENNReal.pow_zero, ENNReal.one_mul]
      rfl

theorem exhausts_of_one (product : IsProduct table laws) (breaks : Break space)
    (one : ∀ start, ∀ error : ENNReal, ENNReal.lt ENNReal.zero error →
      ∃ count, ENNReal.le (survive (stickMoment breaks laws) 1 start count) error) :
    Exhausts (stickMoment breaks laws) := by
  intro start draws positive error errorPositive
  obtain ⟨count, small⟩ := one start error errorPositive
  refine ⟨count, ENNReal.le_trans ?_ small⟩
  rw [← lintegral_survival product, ← lintegral_survival product]
  apply lintegral_mono
  intro point
  obtain ⟨more, rfl⟩ : ∃ more, draws = more + 1 := ⟨draws - 1, by omega⟩
  have atMost := pow_succ_le_self (survival_le_one breaks point count) more
  simpa only [ENNReal.pow_succ, ENNReal.pow_zero, ENNReal.mul_one] using atMost

theorem exhausts_of_uniform (product : IsProduct table laws) (breaks : Break space)
    {ratio : ENNReal} (belowOne : ENNReal.lt ratio ENNReal.one)
    (bounded : ∀ start, ENNReal.le (stickMoment breaks laws start 0 1) ratio) :
    Exhausts (stickMoment breaks laws) := by
  apply exhausts_of_one product breaks
  intro start error positive
  obtain ⟨count, small⟩ := ENNReal.pow_eventually_lt belowOne positive
  exact ⟨count, ENNReal.le_trans (survive_le_pow bounded start count)
    (small count (Nat.le_refl count)).left⟩

theorem weights_sum_one (product : IsProduct table laws) (breaks : Break space)
    (vanishing : ∀ error : ENNReal, ENNReal.lt ENNReal.zero error →
      ∃ count, ENNReal.le (survive (stickMoment breaks laws) 1 0 count) error) :
    table.AEEq (fun point => ENNReal.tsum (weight breaks point)) (fun _ => ENNReal.one) := by
  have deficitMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => space)
      (fun point => ENNReal.sub ENNReal.one (ENNReal.tsum (weight breaks point))) :=
    (ENNRealMeasurable.constant _ _).sub (ENNRealMeasurable.tsum (weight_measurable breaks))
  have below (point : Nat → α) (count : Nat) :
      ENNReal.le (ENNReal.sub ENNReal.one (ENNReal.tsum (weight breaks point)))
        (survival breaks point count) := by
    apply ENNReal.sub_le_iff_le_add.mpr
    rw [← partialSum_add_survival breaks point count, ENNReal.add_comm]
    exact ENNReal.add_le_add_left (ENNReal.partialSum_le_tsum _ count) _
  have vanishes : lintegral table
      (fun point => ENNReal.sub ENNReal.one (ENNReal.tsum (weight breaks point))) = ENNReal.zero := by
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    apply ENNReal.le_of_forall_positive_le_add
    intro error errorPositive
    obtain ⟨count, small⟩ := vanishing error errorPositive
    rw [ENNReal.zero_add]
    refine ENNReal.le_trans (lintegral_mono table fun point => below point count) ?_
    have exact := lintegral_survival product breaks 1 count 0
    simp only [startAt_zero, ENNReal.pow_succ, ENNReal.pow_zero, ENNReal.mul_one] at exact
    rw [exact]
    exact small
  have zero := (lintegral_eq_zero_iff deficitMeasurable).mp vanishes
  refine zero.mono fun point deficit => ?_
  exact ENNReal.le_antisymm (tsum_weight_le_one breaks point)
    (ENNReal.sub_eq_zero_iff_le.mp deficit)

theorem weights_sum_one_of_uniform (product : IsProduct table laws) (breaks : Break space)
    {ratio : ENNReal} (belowOne : ENNReal.lt ratio ENNReal.one)
    (bounded : ∀ start, ENNReal.le (stickMoment breaks laws start 0 1) ratio) :
    table.AEEq (fun point => ENNReal.tsum (weight breaks point)) (fun _ => ENNReal.one) :=
  weights_sum_one product breaks
    (exhausts_of_uniform product breaks belowOne bounded 0 1 (Nat.zero_lt_one))

theorem blockMass_unique (product : IsProduct table laws) (breaks : Break space)
    (exhausts : Exhausts (stickMoment breaks laws)) {candidate : Nat → List Nat → ENNReal}
    (solves : Solves (stickMoment breaks laws) candidate)
    (empty : ∀ start, candidate start [] = ENNReal.one)
    (bounded : ∀ start sizes, (∀ size ∈ sizes, 0 < size) →
      ENNReal.le (candidate start sizes) ENNReal.one)
    (sizes : List Nat) (positive : ∀ size ∈ sizes, 0 < size) (start : Nat) :
    blockMass breaks table start sizes = candidate start sizes :=
  solves_unique (blockMass_solves product breaks) solves exhausts
    (blockMass_empty product breaks) empty (blockMass_le_one product breaks) bounded
    sizes positive start

end Probability.Measure.Stick
