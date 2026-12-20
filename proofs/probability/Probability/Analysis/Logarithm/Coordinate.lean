module

public import Probability.Analysis.Logarithm.Positive
public import Probability.Algebra.Product

/-!
# Zero-extended log coordinates

A nonnegative real is either exactly zero or positive, and only the positive
ones have a logarithm. Its coordinate is therefore `Unit + ℝ`: the left
constructor is exact zero, and the right holds the logarithm of a positive
value. `encode` classifies before it takes a logarithm, so zero never reaches
the totalized `logIntegral`, which returns zero at zero and so cannot tell zero
from one (`exp_log_zero_fails`). `nonnegativeLog` is the measurable equivalence
`ℝ≥0 ≅ Unit + ℝ`.

Every nonnegative operation reads as one coordinate operation. Zero absorbs
products and is the identity of sums, finite products add, sums take
`logSumExp`, a positive divisor subtracts, the root halves and powers repeat
the product. With `zero`, `add`, `one` and `mul` the coordinates form a
commutative semiring, so finite sums and products are `Algebra`'s list folds.
The order puts zero below every finite coordinate.
-/

set_option autoImplicit false

namespace Probability.Analysis.Logarithm

open Probability.Real (NNReal ENNReal)
open Probability.Real.Construction
open Probability.Measure Probability.Measure.Real

noncomputable section

/-- Zero-extended log coordinates: the left constructor is exact zero. -/
public abbrev Coordinate : Type := Sum Unit Carrier

/-- The sum structure on `Unit + ℝ`. -/
@[expose, implicit_reducible] public def coordinateBorel : Space Coordinate :=
  Space.sum (Space.discrete Unit) borel

/-- Classify, then take the logarithm of the positive branch. -/
@[expose] public def encode (value : NNReal) : Coordinate :=
  Sum.map id Positive.log (Positive.classify value.toReal)

/-- Zero decodes to zero, and a finite coordinate to its exponential. -/
@[expose] public def decode : Coordinate → NNReal
  | .inl _ => NNReal.zero
  | .inr coordinate => (Positive.exp coordinate).toNonnegative

private theorem toReal_decode_inr (coordinate : Carrier) :
    (decode (.inr coordinate)).toReal = Probability.Analysis.exp coordinate := by
  show (Positive.exp coordinate).toNonnegative.toReal = _
  rw [Positive.toNonnegative_toReal, Positive.exp_val]

/-- Observation decodes by `exp`, and zero to zero. -/
public theorem toReal_decode (coordinate : Coordinate) :
    (decode coordinate).toReal =
      Sum.elim (fun _ => Dedekind.zero) Probability.Analysis.exp coordinate := by
  cases coordinate with
  | inl _ => rfl
  | inr coordinate => exact toReal_decode_inr coordinate

private theorem not_positive_zero : ¬Ioi Dedekind.zero Dedekind.zero :=
  fun positive => positive.2 (Dedekind.le_refl _)

public theorem encode_zero : encode NNReal.zero = .inl () := by
  unfold encode
  rw [show NNReal.zero.toReal = Dedekind.zero from rfl,
    Positive.classify_of_not_positive _ not_positive_zero]
  rfl

private theorem encode_of_positive (value : NNReal) (positive : NNReal.lt NNReal.zero value) :
    encode value = .inr (Probability.Analysis.Logarithm.logIntegral value.toReal) := by
  unfold encode
  rw [Positive.classify_of_positive value.toReal positive]
  show Sum.inr (Positive.log ⟨value.toReal, positive⟩) = _
  rw [Positive.log_eq]

public theorem decode_encode (value : NNReal) : decode (encode value) = value := by
  rcases NNReal.eq_zero_or_zero_lt value with rfl | positive
  · rw [encode_zero]
    rfl
  · rw [encode_of_positive value positive]
    apply NNReal.ext
    rw [toReal_decode_inr, Probability.Analysis.exp_log _ positive]

public theorem encode_decode (coordinate : Coordinate) : encode (decode coordinate) = coordinate := by
  rcases coordinate with ⟨⟩ | coordinate
  · exact encode_zero
  · have positive : NNReal.lt NNReal.zero (decode (.inr coordinate)) := by
      show Dedekind.lt (NNReal.toReal NNReal.zero) _
      rw [toReal_decode_inr]
      exact Probability.Analysis.exp_positive coordinate
    rw [encode_of_positive _ positive, toReal_decode_inr, Probability.Analysis.log_exp]

/-- The zero classification is measurable, and so is the logarithm on its
positive branch. -/
public theorem encode_measurable :
    MeasurableMap nonnegativeBorel coordinateBorel encode := by
  have toReal : MeasurableMap nonnegativeBorel borel NNReal.toReal :=
    Space.comap_map Subtype.val borel
  have classified : MeasurableMap nonnegativeBorel
      (Space.sum (Space.discrete Unit) positiveBorel)
      (fun value : NNReal => Positive.classify value.toReal) :=
    MeasurableMap.comp Positive.classify_measurable toReal
  have logged : MeasurableMap (Space.sum (Space.discrete Unit) positiveBorel)
      (Space.sum (Space.discrete Unit) borel) (Sum.map id Positive.log) :=
    MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) Positive.log_measurable
  intro set measurable
  exact MeasurableMap.comp logged classified measurable

public theorem decode_measurable :
    MeasurableMap coordinateBorel nonnegativeBorel decode := by
  have positive : MeasurableMap borel nonnegativeBorel
      (fun coordinate : Carrier => (Positive.exp coordinate).toNonnegative) := by
    apply nonnegative_measurable
    have weights : MeasurableMap borel ennrealBorel
        (fun coordinate : Carrier => (Positive.exp coordinate).weight) :=
      MeasurableMap.comp Positive.weight_measurable Positive.exp_measurable
    have equal : (fun coordinate : Carrier => (Positive.exp coordinate).weight) =
        fun coordinate => ENNReal.finite (Positive.exp coordinate).toNonnegative := by
      funext coordinate
      exact Positive.weight_eq_finite _
    rw [equal] at weights
    intro set measurable
    exact weights measurable
  have equal : decode = Sum.elim (fun _ => NNReal.zero)
      (fun coordinate : Carrier => (Positive.exp coordinate).toNonnegative) := by
    funext coordinate
    cases coordinate <;> rfl
  rw [equal]
  intro set measurable
  exact MeasurableMap.sum_elim
    (MeasurableMap.constant (Space.discrete Unit) nonnegativeBorel _)
    positive measurable

/-- `ℝ≥0 ≅ Unit + ℝ`, with exact zero as its own constructor. -/
public def nonnegativeLog :
    MeasurableEquivalence nonnegativeBorel coordinateBorel where
  forward := encode
  inverse := decode
  inverse_forward := decode_encode
  forward_inverse := encode_decode
  forward_measurable := encode_measurable
  inverse_measurable := decode_measurable

public theorem nonnegativeLog_forward : nonnegativeLog.forward = encode := by
  unfold nonnegativeLog
  rfl

public theorem nonnegativeLog_inverse : nonnegativeLog.inverse = decode := by
  unfold nonnegativeLog
  rfl

public theorem encode_eq_zero_iff (value : NNReal) : encode value = .inl () ↔ value = NNReal.zero := by
  constructor
  · intro equal
    rw [← decode_encode value, equal]
    rfl
  · rintro rfl
    exact encode_zero

public theorem encode_one : encode NNReal.one = .inr Dedekind.zero := by
  rw [encode_of_positive NNReal.one NNReal.one_positive]
  exact congrArg Sum.inr Probability.Analysis.Logarithm.log_one

/-- The inclusion of the positive reals lands on the finite branch. -/
public theorem encode_toNonnegative (value : Positive) :
    encode value.toNonnegative = .inr value.log := by
  unfold encode
  rw [Positive.toNonnegative_toReal, Positive.classify_of_positive value.val value.property]
  rfl

/-- Clamp a real into log coordinates: the nonnegative clamp, then `encode`. -/
@[expose] public def clamp (value : Carrier) : Coordinate := encode (NNReal.ofReal value)

public theorem decode_clamp (value : Carrier) : decode (clamp value) = NNReal.ofReal value :=
  decode_encode _

public theorem clamp_of_nonpositive (value : Carrier) (nonpositive : Dedekind.le value Dedekind.zero) :
    clamp value = .inl () := by
  unfold clamp
  rw [NNReal.ofReal_eq_zero_iff.mpr nonpositive]
  exact encode_zero

public theorem clamp_of_positive (value : Carrier) (positive : Dedekind.lt Dedekind.zero value) :
    clamp value = .inr (logIntegral value) := by
  have nonnegative : NNReal.ofReal value = ⟨value, positive.1⟩ :=
    NNReal.ofReal_of_nonnegative positive.1
  unfold clamp
  have lifted : NNReal.lt NNReal.zero ⟨value, positive.1⟩ := positive
  rw [nonnegative, encode_of_positive _ lifted]
  rfl

namespace Coordinate

/-- Exact zero. -/
@[expose] public def zero : Coordinate := .inl ()

/-- One, the finite coordinate zero. -/
@[expose] public def one : Coordinate := .inr Dedekind.zero

/-- Products add finite coordinates, and zero absorbs. -/
@[expose] public def mul : Coordinate → Coordinate → Coordinate
  | .inl _, _ => .inl ()
  | .inr _, .inl _ => .inl ()
  | .inr left, .inr right => .inr (Dedekind.add left right)

/-- Sums take `logSumExp`, and zero is the identity. -/
@[expose] public def add : Coordinate → Coordinate → Coordinate
  | .inl _, right => right
  | .inr left, .inl _ => .inr left
  | .inr left, .inr right => .inr (logSumExp left right)

/-- Division by a positive coordinate. -/
@[expose] public def divPositive : Coordinate → Carrier → Coordinate
  | .inl _, _ => .inl ()
  | .inr left, right => .inr (Dedekind.sub left right)

/-- The root halves a finite coordinate. -/
@[expose] public def sqrt : Coordinate → Coordinate
  | .inl _ => .inl ()
  | .inr value => .inr (Dedekind.mul value (Dedekind.selection.ofRat (1 / 2 : Rat)))

/-- Finite powers, by recursion on `mul`. -/
@[expose] public def pow (value : Coordinate) : Nat → Coordinate
  | 0 => one
  | count + 1 => mul value (pow value count)

/-- A positive coordinate plus a nonnegative one. -/
@[expose] public def addPositive (left : Carrier) : Coordinate → Carrier
  | .inl _ => left
  | .inr right => logSumExp left right

/-- Translation by a real: scaling by `exp amount`. Zero stays zero. -/
@[expose] public def shift (amount : Carrier) : Coordinate → Coordinate
  | .inl _ => .inl ()
  | .inr value => .inr (Dedekind.add value amount)

/-- Zero lies below every finite coordinate. -/
@[expose] public def le : Coordinate → Coordinate → Prop
  | .inl _, _ => True
  | .inr _, .inl _ => False
  | .inr left, .inr right => Dedekind.le left right

@[expose] public def lt (left right : Coordinate) : Prop := le left right ∧ ¬le right left

public theorem add_comm (left right : Coordinate) : add left right = add right left := by
  rcases left with _ | left <;> rcases right with _ | right
  · rfl
  · rfl
  · rfl
  · exact congrArg Sum.inr (logSumExp_comm left right)

public theorem add_assoc (first second third : Coordinate) :
    add (add first second) third = add first (add second third) := by
  rcases first with _ | first <;> rcases second with _ | second <;>
    rcases third with _ | third
  all_goals first
    | rfl
    | exact congrArg Sum.inr (logSumExp_assoc first second third)

public theorem add_zero (value : Coordinate) : add value zero = value := by
  rcases value with _ | value <;> rfl

public theorem mul_comm (left right : Coordinate) : mul left right = mul right left := by
  rcases left with _ | left <;> rcases right with _ | right
  · rfl
  · rfl
  · rfl
  · exact congrArg Sum.inr (Dedekind.add_comm left right)

public theorem mul_assoc (first second third : Coordinate) :
    mul (mul first second) third = mul first (mul second third) := by
  rcases first with _ | first <;> rcases second with _ | second <;>
    rcases third with _ | third
  all_goals first
    | rfl
    | exact congrArg Sum.inr (Dedekind.add_assoc first second third)

public theorem mul_one (value : Coordinate) : mul value one = value := by
  rcases value with _ | value
  · rfl
  · exact congrArg Sum.inr (Dedekind.add_zero value)

public theorem zero_mul (value : Coordinate) : mul zero value = zero :=
  rfl

/-- On the finite branch this is `logSumExp_translate`. -/
public theorem mul_add (first second third : Coordinate) :
    mul first (add second third) = add (mul first second) (mul first third) := by
  rcases first with _ | first
  · rfl
  rcases second with _ | second <;> rcases third with _ | third
  · rfl
  · rfl
  · rfl
  · apply congrArg Sum.inr
    rw [Dedekind.add_comm first second, Dedekind.add_comm first third, logSumExp_translate,
      Dedekind.add_comm]

/-- Zero and `add`. -/
@[expose, reducible] public def additiveLaws :
    Probability.Algebra.AdditiveCommutativeMonoidLaws Coordinate where
  zero := zero
  add := add
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero

/-- One and `mul`. -/
@[expose, reducible] public def multiplicativeLaws :
    Probability.Algebra.MultiplicativeCommutativeMonoidLaws Coordinate where
  one := one
  mul := mul
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  mul_one := mul_one

@[expose, reducible] public def semiring : Probability.Algebra.CommutativeSemiringLaws Coordinate where
  additive := additiveLaws
  multiplicative := multiplicativeLaws
  zero_mul := zero_mul
  mul_add := mul_add

end Coordinate

public theorem decode_zero : decode Coordinate.zero = NNReal.zero :=
  rfl

public theorem decode_one : decode Coordinate.one = NNReal.one := by
  apply NNReal.ext
  rw [show Coordinate.one = .inr Dedekind.zero from rfl, toReal_decode_inr,
    Probability.Analysis.exp_zero]
  rfl

public theorem decode_mul (left right : Coordinate) :
    decode (Coordinate.mul left right) = NNReal.mul (decode left) (decode right) := by
  rcases left with _ | left
  · exact (NNReal.zero_mul _).symm
  rcases right with _ | right
  · exact (NNReal.mul_zero _).symm
  apply NNReal.ext
  rw [show Coordinate.mul (.inr left) (.inr right) = .inr (Dedekind.add left right) from rfl,
    NNReal.toReal_mul, toReal_decode_inr, toReal_decode_inr, toReal_decode_inr,
    Probability.Analysis.exp_add]

public theorem decode_add (left right : Coordinate) :
    decode (Coordinate.add left right) = NNReal.add (decode left) (decode right) := by
  rcases left with _ | left
  · exact (NNReal.zero_add _).symm
  rcases right with _ | right
  · exact (NNReal.add_zero _).symm
  apply NNReal.ext
  rw [show Coordinate.add (.inr left) (.inr right) = .inr (logSumExp left right) from rfl,
    NNReal.toReal_add, toReal_decode_inr, toReal_decode_inr, toReal_decode_inr,
    exp_logSumExp]

/-- Division by `exp right`; zero stays zero. -/
public theorem decode_divPositive (left : Coordinate) (right : Carrier) :
    decode (Coordinate.divPositive left right) =
      NNReal.div (decode left) (Positive.exp right).toNonnegative := by
  rcases left with _ | left
  · exact (NNReal.zero_div _).symm
  apply NNReal.ext
  rw [show Coordinate.divPositive (.inr left) right = .inr (Dedekind.sub left right) from rfl,
    NNReal.toReal_div, toReal_decode_inr, toReal_decode_inr, Positive.toNonnegative_toReal,
    Positive.exp_val, Dedekind.sub_eq_add_neg, Probability.Analysis.exp_add,
    Probability.Analysis.exp_neg, Dedekind.div_eq_mul_inverse]

public theorem decode_sqrt (value : Coordinate) :
    decode (Coordinate.sqrt value) = Probability.Analysis.sqrt (decode value) := by
  rcases value with _ | value
  · exact Probability.Analysis.sqrt_zero.symm
  have root : Positive.exp (Dedekind.mul value (Dedekind.selection.ofRat (1 / 2 : Rat))) =
      Positive.sqrt (Positive.exp value) := by
    rw [← Positive.log_exp value, ← Positive.log_sqrt, Positive.exp_log, Positive.log_exp]
  apply NNReal.ext
  show (Positive.exp (Dedekind.mul value (Dedekind.selection.ofRat (1 / 2 : Rat)))).toNonnegative.toReal =
    (Probability.Analysis.sqrt (Positive.exp value).toNonnegative).toReal
  rw [root, Positive.toNonnegative_toReal, Positive.sqrt_val]

public theorem decode_pow (value : Coordinate) (count : Nat) :
    decode (Coordinate.pow value count) = NNReal.pow (decode value) count := by
  induction count with
  | zero => exact decode_one
  | succ count induction =>
      show decode (Coordinate.mul value (Coordinate.pow value count)) =
        NNReal.mul (decode value) (NNReal.pow (decode value) count)
      rw [decode_mul, induction]

public theorem decode_shift (amount : Carrier) (value : Coordinate) :
    decode (Coordinate.shift amount value) =
      NNReal.mul (Positive.exp amount).toNonnegative (decode value) := by
  rcases value with _ | value
  · exact (NNReal.mul_zero _).symm
  apply NNReal.ext
  rw [show Coordinate.shift amount (.inr value) = .inr (Dedekind.add value amount) from rfl,
    NNReal.toReal_mul, toReal_decode_inr, toReal_decode_inr, Positive.toNonnegative_toReal,
    Positive.exp_val, Probability.Analysis.exp_add, Dedekind.mul_comm]

/-- A positive real plus a nonnegative one, in coordinates. -/
public theorem exp_addPositive (left : Carrier) (right : Coordinate) :
    Positive.exp (Coordinate.addPositive left right) =
      Positive.addNonnegative (Positive.exp left) (decode right) := by
  apply Subtype.ext
  rw [Positive.addNonnegative_val, Positive.exp_val, Positive.exp_val]
  rcases right with _ | right
  · exact (Dedekind.add_zero _).symm
  · rw [toReal_decode_inr]
    exact exp_logSumExp left right

/-- The order: zero lies below every finite coordinate, and finite coordinates
compare as their exponentials do. -/
public theorem le_iff_decode (left right : Coordinate) :
    Coordinate.le left right ↔ NNReal.le (decode left) (decode right) := by
  rcases left with _ | left
  · exact ⟨fun _ => NNReal.zero_le _, fun _ => True.intro⟩
  rcases right with _ | right
  · constructor
    · intro impossible
      exact impossible.elim
    · intro below
      have bounded : Dedekind.le (Probability.Analysis.exp left) Dedekind.zero := by
        have reread : Dedekind.le (decode (.inr left)).toReal (NNReal.toReal NNReal.zero) := below
        rwa [toReal_decode_inr] at reread
      exact (Probability.Analysis.exp_positive left).2 bounded
  · show Dedekind.le left right ↔ Dedekind.le (decode (.inr left)).toReal (decode (.inr right)).toReal
    rw [toReal_decode_inr, toReal_decode_inr]
    constructor
    · intro included
      exact Probability.Analysis.exp_monotone included
    · intro included
      have lowered := Probability.Analysis.Logarithm.log_monotone _ _
        (Probability.Analysis.exp_positive left) included
      rwa [Probability.Analysis.log_exp, Probability.Analysis.log_exp] at lowered

public theorem lt_iff_decode (left right : Coordinate) :
    Coordinate.lt left right ↔ NNReal.lt (decode left) (decode right) := by
  show (Coordinate.le left right ∧ ¬Coordinate.le right left) ↔
    (NNReal.le (decode left) (decode right) ∧ ¬NNReal.le (decode right) (decode left))
  rw [le_iff_decode, le_iff_decode]

end

end Probability.Analysis.Logarithm
