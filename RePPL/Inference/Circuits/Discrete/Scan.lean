module

public import RePPL.Inference.Circuits.Discrete.Run
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Ch.Carrier.Threshold
public import Probability.Analysis.Categorical
public import Probability.Real.Inverse
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Scan

open Probability.Discrete
open Probability.Measure Probability.Measure.Real Probability.Real Probability.Analysis
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Lanes
open Carrier.Base (base)
open Carrier.Threshold (thresholdMeasure)
open Run (Stick thresholdLaw)

/-! A draw of a lane from a literal row of weights has the law of the row's
scan: lane by lane, a flip at the lane's share of what is left, and the lane
drawn is the first whose flip holds. Each lane then carries its weight over the
row's total. -/

/-- A rational as a mass: itself where it is nonnegative, and zero elsewhere. -/
noncomputable def mass (value : Rat) : ENNReal :=
  if nonnegative : 0 ≤ value then ENNReal.ofRat value nonnegative else ENNReal.zero

theorem mass_of_nonneg {value : Rat} (nonnegative : 0 ≤ value) :
    mass value = ENNReal.ofRat value nonnegative :=
  dite_eq_left_of_eq_true (eq_true nonnegative)

theorem mass_zero : mass 0 = ENNReal.zero :=
  (mass_of_nonneg (by decide)).trans ENNReal.ofRat_zero

theorem mass_one : mass 1 = ENNReal.one :=
  (mass_of_nonneg (by decide)).trans ENNReal.ofRat_one

theorem mass_mul {left right : Rat} (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right) :
    mass (left * right) = ENNReal.mul (mass left) (mass right) := by
  rw [mass_of_nonneg leftNonnegative, mass_of_nonneg rightNonnegative,
    mass_of_nonneg (Rat.mul_nonneg leftNonnegative rightNonnegative)]
  exact ENNReal.ofRat_mul left right leftNonnegative rightNonnegative

theorem div_nonneg {left right : Rat} (leftNonnegative : 0 ≤ left) (rightPositive : 0 < right) :
    0 ≤ left / right := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg leftNonnegative (Rat.le_of_lt (Rat.inv_pos.mpr rightPositive))

/-- A literal flip's two masses are the literal and its complement. -/
@[trust_claim] theorem thresholdLaw_literal (literal : Domain.RatIn .unitInterval) (value : Bool) :
    thresholdLaw (Carrier.Uniform.intervalLiteral literal) (Set.singleton value) =
      (if value then Carrier.Threshold.thresholdValue literal
      else Carrier.Threshold.thresholdComplement literal).toENNReal := by
  have law := Carrier.Uniform.uniform_threshold literal
  change (uniform01.map (unitThreshold (Carrier.Uniform.intervalLiteral literal)) _) = _ at law
  change (uniform01.map (unitThreshold (Carrier.Uniform.intervalLiteral literal)) _)
    (Set.singleton value) = _
  rw [law, FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
  change (Carrier.Threshold.thresholdComplement literal *
    (if @decide (false = value) (Classical.propDecidable _) then 1 else 0) +
    (Carrier.Threshold.thresholdValue literal *
      (if @decide (true = value) (Classical.propDecidable _) then 1 else 0) + 0)).toENNReal = _
  cases value <;> simp

theorem thresholdLaw_true (value : Rat) (holds : Domain.unitInterval.HoldsRat value = true) :
    thresholdLaw (Carrier.Uniform.intervalLiteral ⟨value, holds⟩) (Set.singleton true) =
      mass value := by
  rw [thresholdLaw_literal]
  exact (mass_of_nonneg (Domain.holdsRat_unitInterval holds).1).symm

theorem thresholdLaw_false (value : Rat) (holds : Domain.unitInterval.HoldsRat value = true) :
    thresholdLaw (Carrier.Uniform.intervalLiteral ⟨value, holds⟩) (Set.singleton false) =
      mass (1 - value) := by
  rw [thresholdLaw_literal]
  exact (mass_of_nonneg ((Rat.le_iff_sub_nonneg value 1).mp (Domain.holdsRat_unitInterval holds).2)).symm

/-- Every lane's share of a total, against a payoff at the lane's number. -/
noncomputable def shares (total : Rat) : List Rat → Nat → (Nat → ENNReal) → ENNReal
  | [], _, _ => ENNReal.zero
  | weight :: rest, current, payoff =>
      ENNReal.add (ENNReal.mul (mass (weight / total)) (payoff current))
        (shares total rest (current + 1) payoff)

theorem scan_nonneg :
    (weights : List Rat) → (∀ weight, weight ∈ weights → 0 ≤ weight) → 0 ≤ (Stick.scan weights).1
  | [], _ => Rat.le_refl
  | weight :: rest, all =>
      Rat.add_nonneg (all weight List.mem_cons_self)
        (scan_nonneg rest fun other member => all other (List.mem_cons_of_mem _ member))

theorem scan_zero :
    (weights : List Rat) → (∀ weight, weight ∈ weights → 0 ≤ weight) →
      (Stick.scan weights).1 = 0 → ∀ weight, weight ∈ weights → weight = 0
  | [], _, _, _, member => nomatch member
  | weight :: rest, all, total, other, member => by
      have head := all weight List.mem_cons_self
      have restAll : ∀ later, later ∈ rest → 0 ≤ later :=
        fun later inside => all later (List.mem_cons_of_mem _ inside)
      have tail := scan_nonneg rest restAll
      have total : weight + (Stick.scan rest).1 = 0 := total
      rcases List.mem_cons.mp member with same | later
      · rw [same]
        grind
      · exact scan_zero rest restAll (by grind) other later

theorem shares_of_zero (total : Rat) :
    (weights : List Rat) → (∀ weight, weight ∈ weights → weight = 0) → (current : Nat) →
      (payoff : Nat → ENNReal) → shares total weights current payoff = ENNReal.zero
  | [], _, _, _ => rfl
  | weight :: rest, all, current, payoff => by
      change ENNReal.add (ENNReal.mul (mass (weight / total)) (payoff current))
        (shares total rest (current + 1) payoff) = _
      rw [all weight List.mem_cons_self, show (0 : Rat) / total = 0 by grind, mass_zero,
        ENNReal.zero_mul,
        shares_of_zero total rest (fun other member => all other (List.mem_cons_of_mem _ member)),
        ENNReal.add_zero]

/-- Shares of what is left, weighed by what is left over the total, are shares
of the total. -/
theorem shares_scale (later total : Rat) (laterPositive : 0 < later) (totalPositive : 0 < total) :
    (weights : List Rat) → (∀ weight, weight ∈ weights → 0 ≤ weight) → (current : Nat) →
      (payoff : Nat → ENNReal) →
      ENNReal.mul (mass (later / total)) (shares later weights current payoff) =
        shares total weights current payoff
  | [], _, _, _ => ENNReal.mul_zero _
  | weight :: rest, all, current, payoff => by
      have head := all weight List.mem_cons_self
      change ENNReal.mul _ (ENNReal.add (ENNReal.mul (mass (weight / later)) (payoff current))
        (shares later rest (current + 1) payoff)) =
        ENNReal.add (ENNReal.mul (mass (weight / total)) (payoff current))
          (shares total rest (current + 1) payoff)
      rw [ENNReal.mul_add, ← ENNReal.mul_assoc,
        ← mass_mul (div_nonneg (Rat.le_of_lt laterPositive) totalPositive)
          (div_nonneg head laterPositive),
        show later / total * (weight / later) = weight / total by grind,
        shares_scale later total laterPositive totalPositive rest
          (fun other member => all other (List.mem_cons_of_mem _ member))]

/-- A scan's integral gives every lane its weight over the row's total. -/
@[trust_claim] theorem integral_scan :
    (weights : List Rat) → (∀ weight, weight ∈ weights → 0 ≤ weight) →
      0 < (Stick.scan weights).1 → (current : Nat) → (payoff : Nat → ENNReal) →
      Stick.integral (Stick.scan weights).2 current payoff =
        shares (Stick.scan weights).1 weights current payoff
  | [], _, positive, _, _ => absurd positive (by decide)
  | weight :: rest, all, positive, current, payoff => by
      have head := all weight List.mem_cons_self
      have restAll : ∀ later, later ∈ rest → 0 ≤ later :=
        fun later inside => all later (List.mem_cons_of_mem _ inside)
      have tail := scan_nonneg rest restAll
      have positive : 0 < weight + (Stick.scan rest).1 := positive
      change Stick.integral (Stick.test weight (Stick.scan rest).1 :: (Stick.scan rest).2) current
          payoff =
        ENNReal.add
          (ENNReal.mul (mass (weight / (weight + (Stick.scan rest).1))) (payoff current))
          (shares (weight + (Stick.scan rest).1) rest (current + 1) payoff)
      unfold Stick.test
      by_cases empty : (Stick.scan rest).1 = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true empty)]
        have whole : weight / (weight + (Stick.scan rest).1) = 1 := by grind
        rw [whole, mass_one, ENNReal.one_mul,
          shares_of_zero _ rest (scan_zero rest restAll empty), ENNReal.add_zero]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false empty)]
        have laterPositive : 0 < (Stick.scan rest).1 := by grind
        by_cases skip : weight = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true skip)]
          change Stick.integral (Stick.scan rest).2 (current + 1) payoff = _
          rw [integral_scan rest restAll laterPositive (current + 1) payoff, skip,
            show (0 : Rat) / (0 + (Stick.scan rest).1) = 0 by grind, mass_zero, ENNReal.zero_mul,
            ENNReal.zero_add, Rat.zero_add]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false skip)]
          have share := div_nonneg head positive
          have bounded : weight / (weight + (Stick.scan rest).1) ≤ 1 := by
            have complement : weight / (weight + (Stick.scan rest).1) =
                1 - (Stick.scan rest).1 / (weight + (Stick.scan rest).1) := by grind
            have left := div_nonneg tail positive
            grind
          have holds : Domain.unitInterval.HoldsRat (weight / (weight + (Stick.scan rest).1)) =
              true := by
            simpa [Domain.HoldsRat] using And.intro share bounded
          rw [show Stick.interval (weight / (weight + (Stick.scan rest).1)) =
            ⟨weight / (weight + (Stick.scan rest).1), holds⟩ from dite_eq_left_of_eq_true (eq_true holds)]
          change ENNReal.add
              (ENNReal.mul
                (thresholdLaw (Carrier.Uniform.intervalLiteral
                  ⟨weight / (weight + (Stick.scan rest).1), holds⟩) (Set.singleton false))
                (Stick.integral (Stick.scan rest).2 (current + 1) payoff))
              (ENNReal.mul
                (thresholdLaw (Carrier.Uniform.intervalLiteral
                  ⟨weight / (weight + (Stick.scan rest).1), holds⟩) (Set.singleton true))
                (payoff current)) = _
          rw [thresholdLaw_true, thresholdLaw_false,
            integral_scan rest restAll laterPositive (current + 1) payoff,
            show 1 - weight / (weight + (Stick.scan rest).1) =
              (Stick.scan rest).1 / (weight + (Stick.scan rest).1) by grind,
            shares_scale _ _ laterPositive positive rest restAll, ENNReal.add_comm]

/-- Shares over a list of lanes are the sum over the lanes of each one's share. -/
theorem shares_listSum {lane : Type} (total : Rat) (weight : lane → Rat) (value : lane → ENNReal) :
    (lanes : List lane) → (current : Nat) → (payoff : Nat → ENNReal) →
      (∀ position (inside : position < lanes.length),
        payoff (current + position) = value lanes[position]) →
      shares total (lanes.map weight) current payoff =
        ENNReal.additiveLaws.listSum
          (lanes.map fun item => ENNReal.mul (mass (weight item / total)) (value item))
  | [], _, _, _ => rfl
  | item :: rest, current, payoff, reads => by
      have head : payoff current = value item := reads 0 (Nat.zero_lt_succ _)
      have tail := shares_listSum total weight value rest (current + 1) payoff
        (fun position inside => by
          have shifted := reads (position + 1) (Nat.succ_lt_succ inside)
          rw [show current + (position + 1) = current + 1 + position by omega] at shifted
          exact shifted)
      change ENNReal.add (ENNReal.mul (mass (weight item / total)) (payoff current))
          (shares total (rest.map weight) (current + 1) payoff) =
        ENNReal.add (ENNReal.mul (mass (weight item / total)) (value item))
          (ENNReal.additiveLaws.listSum
            (rest.map fun item => ENNReal.mul (mass (weight item / total)) (value item)))
      rw [tail, head]

/-- The total of embedded rational weights is the embedded total. -/
theorem listSum_ofRat {lane : Type} (weight : lane → Rat) (nonnegative : ∀ item, 0 ≤ weight item)
    (weights : lane → NNReal)
    (reads : ∀ item, weights item = NNReal.ofRat (weight item) (nonnegative item)) :
    (lanes : List lane) → (totalNonnegative : 0 ≤ (Stick.scan (lanes.map weight)).1) →
      NNReal.additiveLaws.listSum (lanes.map weights) =
        NNReal.ofRat (Stick.scan (lanes.map weight)).1 totalNonnegative
  | [], _ => NNReal.ofRat_zero.symm
  | item :: rest, _ => by
      have restNonnegative : 0 ≤ (Stick.scan (rest.map weight)).1 :=
        scan_nonneg _ (fun other member => by
          rcases List.mem_map.mp member with ⟨found, _, rfl⟩
          exact nonnegative found)
      change NNReal.add (weights item) (NNReal.additiveLaws.listSum (rest.map weights)) = _
      rw [listSum_ofRat weight nonnegative weights reads rest restNonnegative, reads item]
      exact (NNReal.ofRat_add _ _ (nonnegative item) restNonnegative).symm

theorem div_ofRat (left right : Rat) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (quotientNonnegative : 0 ≤ left / right) :
    NNReal.div (NNReal.ofRat left leftNonnegative) (NNReal.ofRat right rightNonnegative) =
      NNReal.ofRat (left / right) quotientNonnegative := by
  apply NNReal.ext
  rw [NNReal.toReal_div, NNReal.toReal_ofRat, NNReal.toReal_ofRat, NNReal.toReal_ofRat]
  exact (Construction.Dedekind.ofRat_div left right).symm

/-- The lanes of a one-axis index, each with its number. -/
theorem flatMap_single {first second : Type} (function : first → second) :
    (items : List first) → items.flatMap (fun item => [function item]) = items.map function
  | [] => rfl
  | item :: rest => by
      rw [List.flatMap_cons, flatMap_single function rest]
      rfl

theorem enumerate_one (count : Nat) :
    Shape.enumerate [count] = (List.finRange count).map fun coordinate => (coordinate, ()) :=
  flatMap_single _ _

/-- A categorical law over rational weights of positive total is the scan's
integral. -/
@[trust_claim] theorem lintegral_categorical_scan (count : Nat) [NeZero count]
    (weight : Shape.Index [count] → Rat) (nonnegative : ∀ lane, 0 ≤ weight lane)
    (weights : Shape.Index [count] → NNReal)
    (reads : ∀ lane, weights lane = NNReal.ofRat (weight lane) (nonnegative lane))
    (positive : 0 < (Stick.scan ((Shape.enumerate [count]).map weight)).1)
    (payoff : Shape.Index [count] → ENNReal) :
    lintegral (categorical (Shape.enumerate [count]) weights) payoff =
      Stick.integral (Stick.scan ((Shape.enumerate [count]).map weight)).2 0
        (fun lane => payoff (Fin.ofNat count lane, ())) := by
  have all : ∀ value, value ∈ (Shape.enumerate [count]).map weight → 0 ≤ value :=
    fun value member => by
      rcases List.mem_map.mp member with ⟨found, _, rfl⟩
      exact nonnegative found
  rw [integral_scan _ all positive 0,
    shares_listSum _ weight payoff (Shape.enumerate [count]) 0
      (fun lane => payoff (Fin.ofNat count lane, ()))
      (fun position inside => by
        have below : position < count := by
          simpa [enumerate_one] using inside
        simp only [enumerate_one, List.getElem_map, List.getElem_finRange, Nat.zero_add]
        exact congrArg (fun lane => payoff (lane, ())) (Fin.ext (Nat.mod_eq_of_lt below))),
    lintegral_categorical]
  refine congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun lane _ => ?_)
  refine congrArg (fun share => ENNReal.mul share (payoff lane)) ?_
  rw [categoricalShare, listSum_ofRat weight nonnegative weights reads _ (Rat.le_of_lt positive),
    reads lane, div_ofRat _ _ _ _ (div_nonneg (nonnegative lane) positive)]
  exact (mass_of_nonneg _).symm

/-- A row of ones has positive total. -/
theorem scan_ones_positive {lane : Type} :
    (lanes : List lane) → lanes ≠ [] → 0 < (Stick.scan (lanes.map fun _ => (1 : Rat))).1
  | [], nonempty => absurd rfl nonempty
  | _ :: rest, _ => by
      have tail := scan_nonneg (rest.map fun _ => (1 : Rat)) (fun value member => by
        rcases List.mem_map.mp member with ⟨_, _, rfl⟩
        decide)
      change 0 < 1 + (Stick.scan (rest.map fun _ => (1 : Rat))).1
      grind

/-- A draw of a lane from a literal row has the law of the row's scan,
including at total zero, where both read a row of equal weights. -/
@[trust_claim] theorem lintegral_laneDraw (count : Nat) [NeZero count]
    (row : Fin count → Domain.RatIn .nonneg) (weights : Shape.Index [count] → NNReal)
    (reads : ∀ lane, weights lane =
      NNReal.ofRat (row lane.1).val (Domain.holdsRat_nonneg (row lane.1).property))
    (payoff : Shape.Index [count] → ENNReal) :
    lintegral (laneDraw count weights) payoff =
      Stick.integral (Stick.ofRow row) 0 (fun lane => payoff (Fin.ofNat count lane, ())) := by
  have listed : (List.finRange count).map (fun lane => (row lane).val) =
      (Shape.enumerate [count]).map fun lane => (row lane.1).val := by
    rw [enumerate_one, List.map_map]
    rfl
  have total := listSum_ofRat (fun lane : Shape.Index [count] => (row lane.1).val)
    (fun lane => Domain.holdsRat_nonneg (row lane.1).property) weights reads (Shape.enumerate [count])
    (scan_nonneg _ (fun value member => by
      rcases List.mem_map.mp member with ⟨found, _, rfl⟩
      exact Domain.holdsRat_nonneg (row found.1).property))
  unfold Stick.ofRow Stick.row
  rw [listed]
  by_cases empty : (Stick.scan ((Shape.enumerate [count]).map fun lane => (row lane.1).val)).1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true empty), List.map_map, laneDraw_zero count weights (by
      change NNReal.additiveLaws.listSum ((Shape.enumerate [count]).map weights) = NNReal.zero
      rw [total]
      exact (NNReal.ofRat_congr empty).trans NNReal.ofRat_zero)]
    exact lintegral_categorical_scan count (fun _ => 1) (fun _ => by decide) (fun _ => NNReal.one)
      (fun _ => NNReal.ofRat_one.symm)
      (scan_ones_positive _ (indexLanes count).nonempty) payoff
  · rw [ite_eq_right_of_eq_false _ _ (eq_false empty), laneDraw_positive count weights (by
      change NNReal.additiveLaws.listSum ((Shape.enumerate [count]).map weights) ≠ NNReal.zero
      rw [total]
      intro zero
      exact empty (NNReal.ofRat_injective (zero.trans NNReal.ofRat_zero.symm)))]
    exact lintegral_categorical_scan count _ _ weights reads
      (Rat.lt_of_le_of_ne (scan_nonneg _ (fun value member => by
        rcases List.mem_map.mp member with ⟨found, _, rfl⟩
        exact Domain.holdsRat_nonneg (row found.1).property)) (fun zero => empty zero.symm)) payoff

end RePPL.Inference.Circuits.Discrete.Scan
