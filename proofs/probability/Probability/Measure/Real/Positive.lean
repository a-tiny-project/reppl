module

public import Probability.Measure.Real.Borel
public import Probability.Real.Extended.Power
public import Probability.Measure.Embedding.Basic
public import Probability.Measure.Extended.Conversion
public import Probability.Measure.Space.Sum

/-!
# The positive reals

`Positive` is the half-line `(0, ∞)`, the reals in `Ioi 0`, with the subspace
Borel structure. Its inclusion into the real line is the subtype embedding of
the measurable half-line. Its inclusion into the weights, `ofReal`, is a
measurable embedding onto the finite nonzero weights, with inverse `toReal` on
that range. Sums, products, one, inverses, quotients and finite powers stay
positive and carry over to the weights. The guard `classify` sends each real to
the positive reals or, at zero and below, to the unit.
-/

set_option autoImplicit false

namespace Probability.Measure.Real

open Probability.Real (ENNReal)
open Probability.Real.Construction

/-- A strictly positive real number in `(0, ∞)` (written `ℝ>0`), used for
parameters that must stay strictly above zero such as standard deviations,
variances, rates, concentrations, and strictly positive likelihood densities.

Defined as the subtype `{ value : Carrier // Ioi Dedekind.zero value }`.
Enforcing strict positivity in the type prevents division by zero, zero-variance
degenerate Gaussians, and undefined logarithms. -/
public abbrev Positive : Type := {value : Carrier // Ioi Dedekind.zero value}

/-- The standard Borel measurable space on strictly positive real numbers
`(0, ∞)`, allowing probability distributions (such as Gamma or positive density
values) to live directly on `ℝ>0`.

Equipped with the subspace sigma-algebra `Space.comap Subtype.val borel`. -/
@[expose, implicit_reducible] public def positiveBorel : Space Positive :=
  Space.comap (fun value : Positive => value.val) borel

/-- The inclusion into the real line, the subtype embedding of `Ioi 0`. -/
public def positiveEmbedding : MeasurableEmbedding positiveBorel borel :=
  MeasurableEmbedding.subtype (Ioi Dedekind.zero) (measurable_ioi Dedekind.zero)

public theorem positiveEmbedding_function :
    positiveEmbedding.function = fun value : Positive => value.val := by
  unfold positiveEmbedding
  rfl

public theorem positiveEmbedding_range :
    Set.range positiveEmbedding.function = Ioi Dedekind.zero :=
  MeasurableEmbedding.subtype_range _ _

namespace Positive

/-- The weight of a positive real, its finite nonzero extended value. -/
public noncomputable def weight (value : Positive) : ENNReal :=
  ENNReal.ofReal value.val

public theorem weight_eq_ofReal (value : Positive) : value.weight = ENNReal.ofReal value.val := by
  unfold weight
  rfl

public theorem weight_ne_zero (value : Positive) : value.weight ≠ ENNReal.zero :=
  fun equal => value.property.2 (ENNReal.ofReal_eq_zero_iff.mp equal)

public theorem weight_finite (value : Positive) : ENNReal.Finite value.weight :=
  ENNReal.ofReal_finite value.val

public theorem weight_injective : Function.Injective weight := by
  intro left right equal
  apply Subtype.ext
  have toReal_equal := congrArg ENNReal.toReal equal
  rwa [weight, weight, ENNReal.toReal_ofReal left.property.1,
    ENNReal.toReal_ofReal right.property.1] at toReal_equal

public theorem weight_measurable : MeasurableMap positiveBorel ennrealBorel weight :=
  MeasurableMap.comp (ENNRealMeasurable.measurableMap ofReal_measurable)
    (Space.comap_map (fun value : Positive => value.val) borel)

/-- The positive real of a finite nonzero weight, its `toReal`. -/
public noncomputable def ofWeight (total : ENNReal) (nonzero : total ≠ ENNReal.zero)
    (finite : ENNReal.Finite total) : Positive :=
  ⟨ENNReal.toReal total, ENNReal.toReal_nonnegative total, fun nonpositive =>
    nonzero ((ENNReal.ofReal_toReal finite).symm.trans
      (ENNReal.ofReal_eq_zero_iff.mpr nonpositive))⟩

public theorem ofWeight_val (total : ENNReal) (nonzero : total ≠ ENNReal.zero)
    (finite : ENNReal.Finite total) :
    (ofWeight total nonzero finite).val = ENNReal.toReal total := by
  unfold ofWeight
  rfl

public theorem weight_ofWeight (total : ENNReal) (nonzero : total ≠ ENNReal.zero)
    (finite : ENNReal.Finite total) : (ofWeight total nonzero finite).weight = total :=
  ENNReal.ofReal_toReal finite

public theorem ofWeight_weight (value : Positive) (nonzero : value.weight ≠ ENNReal.zero)
    (finite : ENNReal.Finite value.weight) : ofWeight value.weight nonzero finite = value :=
  Subtype.ext (ENNReal.toReal_ofReal value.property.1)

/-- The weights of positive reals are exactly the finite nonzero weights. -/
public theorem weight_range :
    Set.range weight = fun total => total ≠ ENNReal.zero ∧ ENNReal.Finite total := by
  apply Set.ext
  intro total
  constructor
  · rintro ⟨value, rfl⟩
    exact ⟨value.weight_ne_zero, value.weight_finite⟩
  · rintro ⟨nonzero, finite⟩
    exact ⟨ofWeight total nonzero finite, weight_ofWeight total nonzero finite⟩

/-- The product of two positive reals. -/
public noncomputable def mul (left right : Positive) : Positive :=
  ⟨Dedekind.mul left.val right.val, Dedekind.mul_positive left.property right.property⟩

public theorem mul_val (left right : Positive) :
    (mul left right).val = Dedekind.mul left.val right.val := by
  unfold mul
  rfl

/-- The positive real one. -/
public noncomputable def one : Positive :=
  ⟨Dedekind.one, Dedekind.one_positive⟩

public theorem one_val : one.val = Dedekind.one := by
  unfold one
  rfl

public theorem weight_mul (left right : Positive) :
    (mul left right).weight = ENNReal.mul left.weight right.weight := by
  show ENNReal.ofReal (Dedekind.mul left.val right.val) =
    ENNReal.mul (ENNReal.ofReal left.val) (ENNReal.ofReal right.val)
  unfold ENNReal.ofReal
  rw [ENNReal.finite_mul_finite, Probability.Real.NNReal.ofReal_mul left.property.1 right.property.1]

public theorem weight_one : one.weight = ENNReal.one :=
  ENNReal.ofReal_one

/-- The sum of two positive reals. -/
public noncomputable def add (left right : Positive) : Positive :=
  ⟨Dedekind.add left.val right.val, Dedekind.add_positive left.property right.property⟩

public theorem add_val (left right : Positive) :
    (add left right).val = Dedekind.add left.val right.val := by
  unfold add
  rfl

/-- A positive real plus a nonnegative one. -/
public noncomputable def addNonnegative (left : Positive) (right : Probability.Real.NNReal) :
    Positive :=
  ⟨Dedekind.add left.val right.toReal, by
    have sum := Dedekind.add_lt_add_le left.property right.property
    rwa [Dedekind.add_zero] at sum⟩

public theorem addNonnegative_val (left : Positive) (right : Probability.Real.NNReal) :
    (addNonnegative left right).val = Dedekind.add left.val right.toReal := by
  unfold addNonnegative
  rfl

/-- The reciprocal of a positive real. -/
public noncomputable def inverse (value : Positive) : Positive :=
  ⟨Dedekind.inverse value.val, Dedekind.inverse_of_positive_positive value.property⟩

public theorem inverse_val (value : Positive) :
    (inverse value).val = Dedekind.inverse value.val := by
  unfold inverse
  rfl

/-- The quotient of two positive reals. -/
public noncomputable def div (left right : Positive) : Positive :=
  ⟨Dedekind.div left.val right.val, Dedekind.div_positive left.property right.property⟩

public theorem div_val (left right : Positive) :
    (div left right).val = Dedekind.div left.val right.val := by
  unfold div
  rfl

/-- Finite powers, by recursion on multiplication. -/
public noncomputable def pow (value : Positive) : Nat → Positive
  | 0 => one
  | count + 1 => mul value (pow value count)

public theorem pow_zero (value : Positive) : pow value 0 = one := by
  rw [pow.eq_1]

public theorem pow_succ (value : Positive) (count : Nat) :
    pow value (count + 1) = mul value (pow value count) := by
  rw [pow.eq_2]

/-- The inclusion into the nonnegative reals. -/
public def toNonnegative (value : Positive) : Probability.Real.NNReal :=
  ⟨value.val, value.property.1⟩

public theorem toNonnegative_toReal (value : Positive) :
    value.toNonnegative.toReal = value.val := by
  unfold toNonnegative
  rfl

public theorem toNonnegative_injective : Function.Injective toNonnegative := by
  intro left right equal
  apply Subtype.ext
  rw [← toNonnegative_toReal left, ← toNonnegative_toReal right, equal]

/-- The weight is the finite weight of the nonnegative inclusion. -/
public theorem weight_eq_finite (value : Positive) :
    value.weight = ENNReal.finite value.toNonnegative := by
  rw [weight_eq_ofReal, ENNReal.ofReal_of_nonnegative value.property.1]
  rfl

public theorem weight_add (left right : Positive) :
    (add left right).weight = ENNReal.add left.weight right.weight := by
  rw [weight_eq_ofReal, weight_eq_ofReal, weight_eq_ofReal, add_val,
    ENNReal.ofReal_add left.property.1 right.property.1]

public theorem weight_addNonnegative (left : Positive) (right : Probability.Real.NNReal) :
    (addNonnegative left right).weight =
      ENNReal.add left.weight (ENNReal.finite right) := by
  rw [weight_eq_ofReal, weight_eq_ofReal, addNonnegative_val,
    ENNReal.ofReal_add (right := right.toReal) left.property.1 right.property,
    ← ENNReal.toReal_finite right,
    ENNReal.ofReal_toReal_finite right]

public theorem weight_inverse (value : Positive) :
    ENNReal.mul value.weight (inverse value).weight = ENNReal.one := by
  rw [← weight_mul, ← weight_one]
  apply congrArg weight
  apply Subtype.ext
  rw [mul_val, inverse_val, one_val]
  exact Dedekind.mul_inverse_cancel_of_positive value.property

public theorem weight_div (left right : Positive) :
    ENNReal.mul (div left right).weight right.weight = left.weight := by
  rw [← weight_mul]
  apply congrArg weight
  apply Subtype.ext
  rw [mul_val, div_val]
  apply Dedekind.div_mul_cancel left.val
  intro equal
  apply right.property.2
  rw [equal]
  exact Dedekind.le_refl _

public theorem weight_pow (value : Positive) (count : Nat) :
    (pow value count).weight = ENNReal.pow value.weight count := by
  induction count with
  | zero => rw [pow_zero, weight_one, ENNReal.pow_zero]
  | succ count induction => rw [pow_succ, weight_mul, induction, ENNReal.pow_succ]

/-- The positive guard: a positive real goes right, every other real to the unit. -/
public noncomputable def classify (value : Carrier) : Sum Unit Positive :=
  @dite _ (Ioi Dedekind.zero value) (Classical.propDecidable _)
    (fun positive => .inr ⟨value, positive⟩) (fun _ => .inl ())

public theorem classify_of_positive (value : Carrier) (positive : Ioi Dedekind.zero value) :
    classify value = .inr ⟨value, positive⟩ := by
  unfold classify
  exact dite_eq_left_of_eq_true (eq_true positive)

public theorem classify_of_not_positive (value : Carrier) (notPositive : ¬Ioi Dedekind.zero value) :
    classify value = .inl () := by
  unfold classify
  exact dite_eq_right_of_eq_false (eq_false notPositive)

/-- The guard is measurable into the sum of the unit and the positive reals. An
event's preimage is the positive reals inside the Borel set its right side
pulls back from, together with the rest of the line when the event holds the
unit. -/
public theorem classify_measurable :
    MeasurableMap borel (Space.sum (Space.discrete Unit) positiveBorel) classify := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff (fun value : Positive => value.val) borel _).mp
      regionMeasurable.2
  have positiveMeasurable : borel.Measurable (Ioi Dedekind.zero) := measurable_ioi Dedekind.zero
  have equal : Set.preimage classify region =
      Set.union (Set.inter (Ioi Dedekind.zero) target)
        (Set.inter (Set.complement (Ioi Dedekind.zero))
          (Set.preimage (fun _ => ()) (Set.preimage Sum.inl region))) := by
    apply Set.ext
    intro value
    by_cases above : Ioi Dedekind.zero value
    · change region (classify value) ↔ _
      rw [classify_of_positive value above]
      have inTarget : region (.inr ⟨value, above⟩) ↔ target value := by
        have member := congrArg (fun set : Set Positive => set ⟨value, above⟩) same
        exact Iff.of_eq member
      rw [inTarget]
      exact ⟨fun member => Or.inl ⟨above, member⟩, fun member => member.elim
        (fun inside => inside.2) (fun outside => absurd above outside.1)⟩
    · change region (classify value) ↔ _
      rw [classify_of_not_positive value above]
      exact ⟨fun member => Or.inr ⟨above, member⟩, fun member => member.elim
        (fun inside => absurd inside.1 above) (fun outside => outside.2)⟩
  rw [equal]
  exact borel.union (borel.inter positiveMeasurable targetMeasurable)
    (borel.inter (borel.complement positiveMeasurable)
      (MeasurableMap.constant borel (Space.discrete Unit) () regionMeasurable.1))

end Positive

/-- The image of a measurable set of positive reals: the finite nonzero weights
whose `toReal` lies in a Borel set it is the preimage of. -/
private theorem weight_image_measurable (region : Set Positive)
    (measurable : positiveBorel.Measurable region) :
    ennrealBorel.Measurable (Set.image Positive.weight region) := by
  rcases (Space.comap_measurable_iff (fun value : Positive => value.val) borel region).mp
    measurable with ⟨line, lineMeasurable, rfl⟩
  have identity := ENNRealMeasurable.of_measurableMap (MeasurableMap.identity ennrealBorel)
  have equal : Set.image Positive.weight (Set.preimage (fun value : Positive => value.val) line) =
      Set.inter (Set.preimage ENNReal.toReal line)
        (Set.inter
          (Set.complement (Set.preimage (fun total => total) (ennrealSingleton ENNReal.zero)))
          (Set.complement (Set.preimage (fun total => total) (ennrealSingleton ENNReal.top)))) := by
    apply Set.ext
    intro total
    constructor
    · rintro ⟨value, member, rfl⟩
      refine ⟨?_, value.weight_ne_zero, ENNReal.finite_iff_ne_top.mp value.weight_finite⟩
      show line (ENNReal.toReal (ENNReal.ofReal value.val))
      rw [ENNReal.toReal_ofReal value.property.1]
      exact member
    · rintro ⟨member, nonzero, notTop⟩
      have finite := ENNReal.finite_iff_ne_top.mpr notTop
      exact ⟨Positive.ofWeight total nonzero finite, member,
        Positive.weight_ofWeight total nonzero finite⟩
  rw [equal]
  exact ennrealBorel.inter (toReal_measurable lineMeasurable)
    (ennrealBorel.inter (ennrealBorel.complement (identity.singleton ENNReal.zero))
      (ennrealBorel.complement (identity.singleton ENNReal.top)))

/-- The inclusion into the weights, a measurable embedding onto the finite
nonzero weights. -/
public noncomputable def weightEmbedding : MeasurableEmbedding positiveBorel ennrealBorel where
  function := Positive.weight
  injective := Positive.weight_injective
  measurable := Positive.weight_measurable
  image_measurable := weight_image_measurable

public theorem weightEmbedding_function : weightEmbedding.function = Positive.weight := by
  unfold weightEmbedding
  rfl

public theorem weightEmbedding_range :
    Set.range weightEmbedding.function =
      fun total => total ≠ ENNReal.zero ∧ ENNReal.Finite total :=
  Positive.weight_range

end Probability.Measure.Real
