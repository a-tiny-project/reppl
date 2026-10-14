import Problib.Analysis.Exponential
import Problib.Analysis.Gamma.Logarithm
import Problib.Analysis.Trigonometric
import Problib.Analysis.Arctangent.Function
import Problib.Analysis.Gaussian.Cdf.Logarithm
import Problib.Analysis.Pi
import Problib.Analysis.Sqrt
import Problib.Measure.Uniform
import Problib.Probability.Finite.Interpretation
import RePPL.Ch.Finite.Threshold
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Probability
open Problib.Real.Construction

/-- Models the Uniform primitive on an explicit interval Space.
Carries a uniform probability measure and exact threshold laws for all interval literals.
Not general Uniform randomization or a full Church term denotation. -/
structure UniformModel (base : Base) where
  intervalSpace : Space base.unitInterval
  uniform : Measure intervalSpace
  probability : Measure.IsProbability uniform
  threshold_measurable : ∀ literal, MeasurableMap intervalSpace (Space.discrete Bool)
    (fun value => base.intervalLt value (base.intervalLiteral literal))
  threshold_law : ∀ literal,
    uniform.map (fun value => base.intervalLt value (base.intervalLiteral literal))
      (threshold_measurable literal) = (Finite.thresholdMeasure literal).toMeasure (Space.discrete Bool)

/-- Embeds an interval literal into the continuous unit interval subtype. -/
noncomputable def intervalLiteral (literal : IntervalLiteral) : UnitInterval :=
  ⟨Dedekind.selection.ofRat literal.value.val, by
    constructor
    · rw [← Dedekind.ofRat_zero]
      exact (Dedekind.ofRat_le_iff _ _).mpr literal.value.nonnegative
    · rw [← Dedekind.ofRat_one]
      exact (Dedekind.ofRat_le_iff _ _).mpr literal.at_most_one⟩

/-- Embeds a positive literal into the continuous positive reals. -/
noncomputable def positiveLiteral (literal : PosRat) :
    { value : Carrier // Dedekind.lt Dedekind.zero value } :=
  ⟨Dedekind.selection.ofRat literal.val, by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff _ _).mpr literal.property⟩

/-- The square root of a positive real is positive. It is read through
`NNReal.ofReal`, as the real `sqrt` row is, so the two agree on the carrier. -/
@[trust_claim] theorem sqrt_ofReal_positive (value : Carrier) (positive : Dedekind.lt Dedekind.zero value) :
    Dedekind.lt Dedekind.zero (Problib.Analysis.sqrt (NNReal.ofReal value)).val := by
  have embedded : NNReal.lt NNReal.zero (NNReal.ofReal value) := by
    change Dedekind.lt Dedekind.zero (NNReal.ofReal value).toReal
    rw [NNReal.toReal_ofReal positive.left]
    exact positive
  exact Problib.Analysis.sqrt_positive _ embedded

/-- A real read as a positive where it exceeds zero, and the unit elsewhere.
Order on the Dedekind reals is not decidable, so the case is classical, as the
comparison's indicator is. -/
noncomputable def toPositive (value : Carrier) :
    Unit ⊕ { value : Carrier // Dedekind.lt Dedekind.zero value } :=
  @dite _ (Dedekind.lt Dedekind.zero value) (Classical.propDecidable _)
    (fun positive => .inr ⟨value, positive⟩) (fun _ => .inl ())

@[trust_claim] theorem toPositive_of_positive {value : Carrier}
    (positive : Dedekind.lt Dedekind.zero value) : toPositive value = .inr ⟨value, positive⟩ :=
  dite_eq_left_of_eq_true (eq_true positive)

@[trust_claim] theorem toPositive_of_not_positive {value : Carrier}
    (notPositive : ¬Dedekind.lt Dedekind.zero value) : toPositive value = .inl () :=
  dite_eq_right_of_eq_false (eq_false notPositive)

/-! ### The natural floor -/

/-- A property of naturals that holds somewhere holds at a least natural. -/
@[trust_claim] theorem exists_least {property : Nat → Prop} (found : ∃ n, property n) :
    ∃ n, property n ∧ ∀ m, m < n → ¬property m := by
  obtain ⟨n, holds⟩ := found
  induction n using Nat.strongRecOn with
  | ind n induction =>
      by_cases earlier : ∃ m, m < n ∧ property m
      · obtain ⟨m, below, holdsAt⟩ := earlier
        exact induction m below holdsAt
      · exact ⟨n, holds, fun m below holdsAt => earlier ⟨m, below, holdsAt⟩⟩

/-- A real lies below the successor of `n`. -/
def BelowSucc (value : Carrier) (n : Nat) : Prop :=
  Dedekind.lt value (Dedekind.selection.ofRat ((n + 1 : Nat) : Rat))

@[trust_claim] theorem exists_belowSucc (value : Carrier) : ∃ n, BelowSucc value n := by
  obtain ⟨n, above⟩ := Dedekind.exists_nat_strict_upper value
  exact ⟨n, Dedekind.lt_of_lt_of_le above
    ((Dedekind.ofRat_le_iff _ _).mpr (by rw [Rat.natCast_add]; grind))⟩

/-- The floor of a real as a natural: the least `n` the real lies below `n + 1`
of. It is `⌊x⌋` at `x ≥ 0`, and zero below, where every `n` qualifies. Order on
the Dedekind reals is not decidable, so the least natural is chosen
classically, as the guard's case is. -/
noncomputable def natFloor (value : Carrier) : Nat :=
  Classical.choose (exists_least (exists_belowSucc value))

/-- The floor is `n` exactly where the real lies below `n + 1` and below no
earlier successor. -/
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

/-- The rational floor brackets its value: the value lies below the
successor of its clamped floor, and at or above every earlier successor. -/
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

/-- The floor of a rational is its clamped rational floor, so the continuous
base agrees with the exact one on every literal. -/
@[trust_claim] theorem natFloor_ofRat (value : Rat) :
    natFloor (Dedekind.selection.ofRat value) = value.floor.toNat := by
  rw [natFloor_eq_iff]
  obtain ⟨above, below⟩ := floor_bracket value
  refine ⟨(Dedekind.ofRat_lt_iff _ _).mpr above, fun m less less' => ?_⟩
  have strict := (Dedekind.ofRat_lt_iff _ _).mp less'
  exact absurd (below m less) (Rat.not_le.mpr strict)

/-- Concrete continuous base carrier using Dedekind reals, NNReal, the positive
reals as a subtype of them, and UnitInterval.

Arithmetic is Problib's own on the Dedekind carrier. Division is total:
`Dedekind.div` is multiplication by `Dedekind.inverse`, which is zero at zero,
so `value / 0 = 0` here as it is in the exact base. `realDiv_zero` below pins
it, and `Measure.Real.inverse_measurable` proves the reciprocal measurable
including that value, so the convention costs the kernel nothing.

Comparison is a Boolean, not a proposition, because `Base.realLt` has to feed
`ite` at a value type. Order on the Dedekind reals is not decidable, so the
Boolean is the classical indicator, exactly as `intervalLt` already is. The
nonnegative comparison is read through the embedding into the extended reals,
because that embedding is what the nonnegative carrier's space is pulled back
along. -/
@[implicit_reducible] noncomputable def base : Base where
  real := Carrier
  nnreal := NNReal
  positive := { value : Carrier // Dedekind.lt Dedekind.zero value }
  unitInterval := UnitInterval
  realLiteral := Dedekind.selection.ofRat
  nnrealLiteral := fun value => NNReal.ofRat value.val value.nonnegative
  positiveLiteral := positiveLiteral
  intervalLiteral := intervalLiteral
  intervalLt := fun left right => unitThreshold right left
  realAdd := Dedekind.add
  realMul := Dedekind.mul
  realSub := Dedekind.sub
  realDiv := Dedekind.div
  natToReal := fun value => Dedekind.selection.ofRat (value : Rat)
  natFloor := natFloor
  intervalToReal := fun value => value.val
  toNNReal := NNReal.ofReal
  nnrealToReal := NNReal.toReal
  positiveToReal := fun value => value.val
  positiveToNNReal := fun value => ⟨value.val, value.property.left⟩
  intervalToNNReal := fun value => ⟨value.val, value.property.left⟩
  positiveAdd := fun left right =>
    ⟨Dedekind.add left.val right.val, Dedekind.add_positive left.property right.property⟩
  positiveAddNNReal := fun left right =>
    ⟨Dedekind.add left.val right.val, by
      have sum := Dedekind.add_lt_add_le left.property right.property
      rwa [Dedekind.add_zero] at sum⟩
  positiveMul := fun left right =>
    ⟨Dedekind.mul left.val right.val, Dedekind.mul_positive left.property right.property⟩
  positiveDiv := fun left right =>
    ⟨Dedekind.div left.val right.val, Dedekind.div_positive left.property right.property⟩
  realDivPositive := fun left right => Dedekind.div left right.val
  positiveSqrt := fun value =>
    ⟨(Problib.Analysis.sqrt (NNReal.ofReal value.val)).val,
      sqrt_ofReal_positive value.val value.property⟩
  expPositive := fun value => ⟨Problib.Analysis.exp value, Problib.Analysis.exp_positive value⟩
  logPositive := fun value => Problib.Analysis.Logarithm.logIntegral value.val
  lgamma := fun value => Problib.Analysis.lgamma value.val
  log1p := fun value =>
    Problib.Analysis.Logarithm.logIntegral (Dedekind.add (Dedekind.selection.ofRat 1) value)
  sin := Problib.Analysis.sin
  cos := Problib.Analysis.cos
  atan := Problib.Analysis.atan
  normalCdf := fun value =>
    ⟨Problib.Analysis.Gaussian.cdf value, Problib.Analysis.Gaussian.cdf_nonnegative value,
      Problib.Analysis.Gaussian.cdf_le_one value⟩
  logNormalCdf := Problib.Analysis.Gaussian.logCdf
  positivePi := ⟨Problib.Analysis.pi, Problib.Analysis.pi_positive⟩
  toPositive := toPositive
  realNeg := Dedekind.neg
  realLt := fun left right =>
    Problib.Measure.boolIndicator (fun value => Dedekind.lt value right) left
  nnrealAdd := NNReal.add
  nnrealMul := NNReal.mul
  nnrealLt := fun left right =>
    Problib.Measure.boolIndicator
      (fun value => ENNReal.lt (ENNReal.finite value) (ENNReal.finite right)) left

/-- The continuous base divides by zero to zero, as the exact base does. -/
@[trust_claim] theorem realDiv_zero (value : Carrier) :
    base.realDiv value Dedekind.zero = Dedekind.zero :=
  Dedekind.div_zero value

/-- The continuous base compares embedded rationals as the rationals compare. -/
@[trust_claim] theorem realLt_ofRat (left right : Rat) :
    base.realLt (base.realLiteral left) (base.realLiteral right) = decide (left < right) := by
  by_cases less : left < right
  · rw [decide_eq_true less]
    exact @decide_eq_true _ (Classical.propDecidable _) ((Dedekind.ofRat_lt_iff left right).mpr less)
  · rw [decide_eq_false less]
    exact @decide_eq_false _ (Classical.propDecidable _) (mt (Dedekind.ofRat_lt_iff left right).mp less)

/-- Clamping an included weight returns the weight: the inclusion lands at or
above zero, where the clamp keeps its value. -/
@[trust_claim] theorem toNNReal_nnrealToReal (value : NNReal) :
    base.toNNReal (base.nnrealToReal value) = value :=
  NNReal.ofReal_toReal value

/-- A nonnegative value spelled `toNNReal (toReal w)` evaluates to `w` at
every environment. -/
@[trust_claim] theorem toNNReal_nnrealToReal_eval {context : Ctx} (weight : context ⊢ ℝ≥0)
    (pure : Pure (Val.toNNReal (Val.nnrealToReal weight))) (environment : Env base context) :
    (Val.toNNReal (Val.nnrealToReal weight)).eval base pure environment =
      weight.eval base pure environment :=
  toNNReal_nnrealToReal (weight.eval base pure environment)

/-- The threshold predicate is a measurable map from `unitBorel` to discrete `Bool`. -/
@[trust_claim] theorem threshold_measurable (literal : IntervalLiteral) :
    MeasurableMap unitBorel (Space.discrete Bool)
      (fun value => base.intervalLt value (base.intervalLiteral literal)) :=
  unitThreshold_measurable (intervalLiteral literal)

/-- Pushing forward `uniform01` under the threshold predicate equals the interpreted
rational threshold table for every `IntervalLiteral`, including 0 and 1. -/
@[trust_claim] theorem uniform_threshold (literal : IntervalLiteral) :
    uniform01.map (fun value => base.intervalLt value (base.intervalLiteral literal))
      (threshold_measurable literal) = (Finite.thresholdMeasure literal).toMeasure (Space.discrete Bool) := by
  apply Measure.IsProbability.bool_ext
    (uniform01_isProbability.map _ (threshold_measurable literal))
    ((Finite.thresholdMeasure literal).toMeasure_isProbability _ (Finite.thresholdMeasure_total literal))
  change (uniform01.map (unitThreshold (intervalLiteral literal)) _ ) (Set.singleton true) = _
  rw [uniform01_threshold_true, FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
  have integral : (Finite.thresholdMeasure literal).integral
      (fun value => if @decide ((Set.singleton true) value) (Classical.propDecidable _) then 1 else 0) =
      literal.value := by
    change Finite.IntervalLiteral.complement literal *
      (if @decide (false = true) (Classical.propDecidable _) then 1 else 0) +
      (literal.value * (if @decide (true = true) (Classical.propDecidable _) then 1 else 0) + 0) = literal.value
    simp
  rw [integral]
  change ENNReal.ofReal (Dedekind.selection.ofRat literal.value.val) = literal.value.toENNReal
  exact ENNReal.ofReal_toReal (NNRat.toENNReal_finite literal.value)

/-- Concrete instance of `UniformModel` using Dedekind reals and actual `uniform01`. -/
@[trust_claim] noncomputable def uniformModel : UniformModel base where
  intervalSpace := unitBorel
  uniform := uniform01
  probability := uniform01_isProbability
  threshold_measurable := threshold_measurable
  threshold_law := uniform_threshold

end RePPL.Ch.Semantics
