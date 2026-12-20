module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Carrier.Domain
public import RePPL.Ch.Carrier.Smooth
public import Probability.Analysis.Exponential
public import Probability.Analysis.Gamma.Logarithm
public import Probability.Analysis.Trigonometric
public import Probability.Analysis.Arctangent.Function
public import Probability.Analysis.Gaussian.Cdf.LogCdf
public import Probability.Analysis.Pi
public import Probability.Measure.Space.Indicator
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Base

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

noncomputable def classify (holds : Carrier → Prop) (value : Carrier) :
    Unit ⊕ { value : Carrier // holds value } :=
  @dite _ (holds value) (Classical.propDecidable _) (fun inside => .inr ⟨value, inside⟩)
    (fun _ => .inl ())

@[trust_claim] theorem classify_of_holds {holds : Carrier → Prop} {value : Carrier}
    (inside : holds value) : classify holds value = .inr ⟨value, inside⟩ :=
  dite_eq_left_of_eq_true (eq_true inside)

@[trust_claim] theorem classify_of_not_holds {holds : Carrier → Prop} {value : Carrier}
    (outside : ¬holds value) : classify holds value = .inl () :=
  dite_eq_right_of_eq_false (eq_false outside)

theorem classify_inr_val {holds : Carrier → Prop} {value : Carrier}
    {answer : { x : Carrier // holds x }} (selected : classify holds value = .inr answer) :
    answer.val = value := by
  unfold classify at selected
  split at selected
  next inside => exact (congrArg Subtype.val (Sum.inr.inj selected)).symm
  next outside => cases selected

@[trust_claim] theorem exists_least {property : Nat → Prop} (found : ∃ n, property n) :
    ∃ n, property n ∧ ∀ m, m < n → ¬property m := by
  obtain ⟨n, holds⟩ := found
  induction n using Nat.strongRecOn with
  | ind n induction =>
      by_cases earlier : ∃ m, m < n ∧ property m
      · obtain ⟨m, below, holdsAt⟩ := earlier
        exact induction m below holdsAt
      · exact ⟨n, holds, fun m below holdsAt => earlier ⟨m, below, holdsAt⟩⟩

def BelowSucc (value : Carrier) (n : Nat) : Prop :=
  Dedekind.lt value (Dedekind.selection.ofRat ((n + 1 : Nat) : Rat))

@[trust_claim] theorem exists_belowSucc (value : Carrier) : ∃ n, BelowSucc value n := by
  obtain ⟨n, above⟩ := Dedekind.exists_nat_strict_upper value
  exact ⟨n,
    Dedekind.lt_of_lt_of_le above
      ((Dedekind.ofRat_le_iff _ _).mpr (by rw [Rat.natCast_add]; grind))⟩

noncomputable def natFloor (value : Carrier) : Nat :=
  Classical.choose (exists_least (exists_belowSucc value))

@[trust_claim] theorem natFloor_eq_iff (value : Carrier) (n : Nat) :
    natFloor value = n ↔ BelowSucc value n ∧ ∀ m, m < n → ¬BelowSucc value m := by
  have spec := Classical.choose_spec (exists_least (exists_belowSucc value))
  constructor
  · intro equal
    rw [← equal]
    exact spec
  · intro ⟨below, least⟩
    change Classical.choose (exists_least (exists_belowSucc value)) = n
    rcases Nat.lt_trichotomy (Classical.choose (exists_least (exists_belowSucc value))) n with
      less | equal | greater
    · exact absurd spec.1 (least _ less)
    · exact equal
    · exact absurd below (spec.2 n greater)

@[trust_claim] theorem floor_bracket (value : Rat) :
    value < ((value.floor.toNat + 1 : Nat) : Rat) ∧
      ∀ m : Nat, m < value.floor.toNat → ((m + 1 : Nat) : Rat) ≤ value := by
  have above := Rat.lt_floor_add_one value
  have below := Rat.floor_le value
  constructor
  · by_cases nonnegative : 0 ≤ value.floor
    · have cast : ((value.floor.toNat + 1 : Nat) : Rat) = ((value.floor + 1 : Int) : Rat) := by
        rw [← Rat.intCast_natCast]
        congr 1
        omega
      rw [cast]
      exact above
    · have cast : ((value.floor.toNat + 1 : Nat) : Rat) = ((1 : Int) : Rat) := by
        rw [← Rat.intCast_natCast]
        congr 1
        omega
      have bound : ((value.floor + 1 : Int) : Rat) ≤ ((1 : Int) : Rat) :=
        Rat.intCast_le_intCast.mpr (by omega)
      rw [cast]
      grind
  · intro m less
    have cast : ((m + 1 : Nat) : Rat) = ((m + 1 : Int) : Rat) := by
      rw [← Rat.intCast_natCast]
      rfl
    rw [cast]
    exact Rat.le_trans (Rat.intCast_le_intCast.mpr (by omega)) below

@[trust_claim] theorem natFloor_ofRat (value : Rat) :
    natFloor (Dedekind.selection.ofRat value) = value.floor.toNat := by
  rw [natFloor_eq_iff]
  obtain ⟨above, below⟩ := floor_bracket value
  refine ⟨(Dedekind.ofRat_lt_iff _ _).mpr above, fun m less less' => ?_⟩
  have strict := (Dedekind.ofRat_lt_iff _ _).mp less'
  exact absurd (below m less) (Rat.not_le.mpr strict)

@[implicit_reducible] noncomputable def base : Syntax.Core.Base where
  real := Domain.DomainReal
  In := Syntax.Type.Domain.Holds
  in_all := fun _ => True.intro
  mono := Syntax.Type.Domain.Holds.mono
  rat := Dedekind.selection.ofRat
  rat_mem := Syntax.Type.Domain.holdsRat_sound
  clamp := fun x => (NNReal.ofReal x).toReal
  clamp_mem := fun x => (NNReal.ofReal x).property
  classify := fun d => classify d.Holds
  classify_inr := classify_inr_val
  add := Dedekind.add
  add_mem := Syntax.Type.Domain.addRow_sound
  mul := Dedekind.mul
  mul_mem := Syntax.Type.Domain.mulRow_sound
  sub := Dedekind.sub
  neg := Dedekind.neg
  div := fun x y => Dedekind.div x y.val
  div_mem := fun row left right => Syntax.Type.Domain.divRow_sound row left right
  sqrt := fun x => Syntax.Type.Domain.realSqrt x.val
  sqrt_mem := fun row holds => Syntax.Type.Domain.sqrtRow_sound row holds
  exp := Probability.Analysis.exp
  exp_mem := Probability.Analysis.exp_positive
  log := fun x => Probability.Analysis.Logarithm.logIntegral x.val
  lgamma := fun x => Probability.Analysis.lgamma x.val
  log1p := fun x =>
    Probability.Analysis.Logarithm.logIntegral (Dedekind.add (Dedekind.selection.ofRat 1) x.val)
  sin := Probability.Analysis.sin
  cos := Probability.Analysis.cos
  atan := Probability.Analysis.atan
  normalCdf := Probability.Analysis.Gaussian.cdf
  normalCdf_mem := fun x =>
    ⟨Probability.Analysis.Gaussian.cdf_nonnegative x, Probability.Analysis.Gaussian.cdf_le_one x⟩
  logNormalCdf := Probability.Analysis.Gaussian.logCdf
  tanh := Smooth.tanh
  logistic := Smooth.logistic
  logistic_mem := fun x => ⟨Smooth.logistic_nonnegative x, Smooth.logistic_le_one x⟩
  pi := Probability.Analysis.pi
  pi_mem := Probability.Analysis.pi_positive
  natFloor := natFloor
  lt := fun left right => boolIndicator (fun value => Dedekind.lt value right) left

end RePPL.Ch.Carrier.Base
