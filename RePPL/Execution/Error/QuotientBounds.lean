module

public import RePPL.Execution.Error.CombineTrees
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.QuotientBounds

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Choir.Binary64
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

private theorem quotient_difference {a b x y : DomainReal} (bNonzero : b ≠ zero)
    (yNonzero : y ≠ zero) :
    sub (div a b) (div x y) =
      add (div (sub a x) b) (Dedekind.mul x (div (sub y b) (Dedekind.mul b y))) := by
  rw [← sub_add_sub (div a b) (div x b) (div x y), ← sub_div, div_eq_mul_inverse x b,
    div_eq_mul_inverse x y, ← mul_sub, inverse_sub bNonzero yNonzero]

@[trust_claim] theorem quotient_perturbation {a b x y : DomainReal}
    {numeratorError denominatorError floor : Rat}
    (numerator : ValueRelations.RealClose numeratorError a x)
    (denominator : ValueRelations.RealClose denominatorError b y)
    (floorBelow : le (selection.ofRat floor) y) (margin : denominatorError < floor) :
    le (Probability.Analysis.Real.abs (sub (div a b) (div x y)))
      (add (div (selection.ofRat numeratorError) (selection.ofRat (floor - denominatorError)))
        (Dedekind.mul (Probability.Analysis.Real.abs x)
          (div (selection.ofRat denominatorError)
            (Dedekind.mul (selection.ofRat floor)
              (selection.ofRat (floor - denominatorError)))))) := by
  have floorPositiveRat : (0 : Rat) < floor := by grind [denominator.1]
  have gapPositiveRat : (0 : Rat) < floor - denominatorError := by grind
  have floorPositive : lt zero (selection.ofRat floor) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr floorPositiveRat
  have gapPositive : lt zero (selection.ofRat (floor - denominatorError)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr gapPositiveRat
  have gapBelow : le (selection.ofRat (floor - denominatorError)) b := by
    have shifted := add_le_add floorBelow (le_refl (neg (selection.ofRat denominatorError)))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← ofRat_sub] at shifted
    exact le_trans shifted denominator.lower
  have bPositive := lt_of_lt_of_le gapPositive gapBelow
  have yPositive := lt_of_lt_of_le floorPositive floorBelow
  have bNonzero := nonzero_of_positive bPositive
  have yNonzero := nonzero_of_positive yPositive
  have first : le (Probability.Analysis.Real.abs (div (sub a x) b))
      (div (selection.ofRat numeratorError) (selection.ofRat (floor - denominatorError))) := by
    rw [Probability.Analysis.Real.abs_div, Probability.Analysis.Real.abs_of_nonnegative bPositive.1]
    exact le_trans (div_le_div_right bPositive numerator.2)
      (div_le_div_of_positive
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr numerator.1) gapPositive gapBelow)
  have denominatorDifference : le (Probability.Analysis.Real.abs (sub y b))
      (selection.ofRat denominatorError) := by
    rw [Probability.Analysis.Real.abs_sub_comm]
    exact denominator.2
  have productBelow : le
      (Dedekind.mul (selection.ofRat floor) (selection.ofRat (floor - denominatorError)))
      (Dedekind.mul b y) := by
    have first := mul_le_mul_nonnegative_right gapBelow floorPositive.1
    have second := mul_le_mul_nonnegative_left floorBelow bPositive.1
    rw [mul_comm (selection.ofRat floor) (selection.ofRat (floor - denominatorError))]
    exact le_trans first second
  have productPositive := mul_positive bPositive yPositive
  have lowerProductPositive := mul_positive floorPositive gapPositive
  have inverseError : le (Probability.Analysis.Real.abs (div (sub y b) (Dedekind.mul b y)))
      (div (selection.ofRat denominatorError)
        (Dedekind.mul (selection.ofRat floor) (selection.ofRat (floor - denominatorError)))) := by
    rw [Probability.Analysis.Real.abs_div,
      Probability.Analysis.Real.abs_of_nonnegative productPositive.1]
    exact le_trans (div_le_div_right productPositive denominatorDifference)
      (div_le_div_of_positive
        (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr denominator.1) lowerProductPositive
        productBelow)
  have second :=
    mul_le_mul_nonnegative_left inverseError (Probability.Analysis.Real.abs_nonnegative x)
  rw [← Probability.Analysis.Real.abs_mul] at second
  rw [quotient_difference bNonzero yNonzero]
  exact le_trans (Probability.Analysis.Real.abs_add_le _ _) (add_le_add first second)

def quotientInputError (numeratorError denominatorError floor magnitude : Rat) : Rat :=
  numeratorError / (floor - denominatorError) +
    magnitude * (denominatorError / (floor * (floor - denominatorError)))

private theorem nonnegative_div {numerator denominator : Rat} (nonnegative : 0 ≤ numerator)
    (positive : 0 < denominator) : 0 ≤ numerator / denominator := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg nonnegative (Rat.le_of_lt (Rat.inv_pos.mpr positive))

@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RealClose.quotient
    {a b x y : DomainReal} {numeratorError denominatorError floor magnitude : Rat}
    (numerator : ValueRelations.RealClose numeratorError a x)
    (denominator : ValueRelations.RealClose denominatorError b y)
    (floorBelow : le (selection.ofRat floor) y) (margin : denominatorError < floor)
    (magnitudeNonnegative : 0 ≤ magnitude)
    (magnitudeBound : le (Probability.Analysis.Real.abs x) (selection.ofRat magnitude)) :
    ValueRelations.RealClose (quotientInputError numeratorError denominatorError floor magnitude)
      (div a b) (div x y) := by
  have gapPositive : (0 : Rat) < floor - denominatorError := by grind
  have floorPositive : (0 : Rat) < floor := by grind [denominator.1]
  have productPositive := Rat.mul_pos floorPositive gapPositive
  have inverseNonnegative := nonnegative_div denominator.1 productPositive
  refine ⟨Rat.add_nonneg (nonnegative_div numerator.1 gapPositive)
      (Rat.mul_nonneg magnitudeNonnegative inverseNonnegative),
    ?_⟩
  have bound := quotient_perturbation numerator denominator floorBelow margin
  have inverseNonnegativeReal : le zero
      (div (selection.ofRat denominatorError)
        (Dedekind.mul (selection.ofRat floor) (selection.ofRat (floor - denominatorError)))) := by
    rw [← ofRat_mul, ← ofRat_div, ← ofRat_zero]
    exact (ofRat_le_iff _ _).mpr inverseNonnegative
  have magnitude := mul_le_mul_nonnegative_right magnitudeBound inverseNonnegativeReal
  have total := le_trans bound (add_le_add (le_refl _) magnitude)
  simpa only [quotientInputError, ofRat_add, ofRat_mul, ofRat_div] using total

def PairDivisionLaw (numerator denominator : ProfileSemantics.RealWords)
    (output : Storage.WideWeight) (error : Rat) : Prop :=
  ∃ a b : Rat,
    numerator.meaning = .finite a ∧
      denominator.meaning = .finite b ∧
      b ≠ 0 ∧
      ValueRelations.ScalarError error (.pair output) (selection.ofRat (a / b))

@[trust_claim] theorem PairDivisionLaw.refines {numerator denominator : ProfileSemantics.RealWords}
    {output : Storage.WideWeight}
    {numeratorError denominatorError divisionError floor magnitude : Rat} {x y : DomainReal}
    (law : PairDivisionLaw numerator denominator output divisionError)
    (numeratorRelated : ValueRelations.ScalarError numeratorError numerator x)
    (denominatorRelated : ValueRelations.ScalarError denominatorError denominator y)
    (floorBelow : le (selection.ofRat floor) y) (margin : denominatorError < floor)
    (magnitudeNonnegative : 0 ≤ magnitude)
    (magnitudeBound : le (Probability.Analysis.Real.abs x) (selection.ofRat magnitude)) :
    ValueRelations.ScalarError
      (divisionError + quotientInputError numeratorError denominatorError floor magnitude)
      (.pair output) (div x y) := by
  obtain ⟨a, b, aRead, bRead, _nonzero, value, represented, rounded⟩ := law
  have inputs := (numeratorRelated.decoded aRead).quotient (denominatorRelated.decoded bRead)
    floorBelow margin magnitudeNonnegative magnitudeBound
  rw [ofRat_div] at rounded
  exact ⟨value, represented, rounded.trans inputs⟩

@[trust_claim] theorem quotient_with_boundary {numerator denominator : ProfileSemantics.RealWords}
    {quotient : Storage.WideWeight} {output : UInt64}
    {numeratorError denominatorError divisionError boundaryError floor magnitude : Rat}
    {x y : DomainReal} (division : PairDivisionLaw numerator denominator quotient divisionError)
    (boundary : CombineTrees.NarrowingWitness quotient output boundaryError)
    (numeratorRelated : ValueRelations.ScalarError numeratorError numerator x)
    (denominatorRelated : ValueRelations.ScalarError denominatorError denominator y)
    (floorBelow : le (selection.ofRat floor) y) (margin : denominatorError < floor)
    (magnitudeNonnegative : 0 ≤ magnitude)
    (magnitudeBound : le (Probability.Analysis.Real.abs x) (selection.ofRat magnitude)) :
    ValueRelations.ScalarError
      (boundaryError +
        (divisionError + quotientInputError numeratorError denominatorError floor magnitude))
      (.scalar output) (div x y) :=
  boundary.refines (division.refines numeratorRelated denominatorRelated floorBelow margin
    magnitudeNonnegative magnitudeBound)

/-- Evidence-floor-free division in `RatioClose`: dividing a nonnegative numerator `a` by
a positive total evidence `b` cancels the scale of `y` completely, requiring ONLY `0 < y`
(with no `denominatorError < floor <= y` premise). -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.RatioClose.div
    {a b x y : DomainReal} {loA hiA loZ hiZ : Rat}
    (numerator : ValueRelations.RatioClose loA hiA a x)
    (denominator : ValueRelations.RatioClose loZ hiZ b y)
    (positive : lt zero y) :
    ValueRelations.RatioClose (loA / hiZ) (hiA / loZ) (div a b) (div x y) := by
  have hiZPos := denominator.hi_pos
  have loZPos := denominator.lo_pos
  have loDivPos : 0 < loA / hiZ := by
    rw [Rat.div_def]; exact Rat.mul_pos numerator.1 (Rat.inv_pos.mpr hiZPos)
  have loDivLeOne : loA / hiZ ≤ 1 :=
    (Probability.Analysis.Enclosure.div_le_iff_le_mul hiZPos).mpr
      (by rw [Rat.one_mul]; exact Rat.le_trans numerator.2.1 denominator.2.2.1)
  have hiDivGeOne : 1 ≤ hiA / loZ :=
    (Probability.Analysis.Enclosure.le_div_iff_mul_le loZPos).mpr
      (by rw [Rat.one_mul]; exact Rat.le_trans denominator.2.1 numerator.2.2.1)
  have bPos : lt zero b := denominator.pos_iff.mpr positive
  have invBPos : lt zero (inverse b) := inverse_of_positive_positive bPos
  have invYPos : lt zero (inverse y) := inverse_of_positive_positive positive
  have hiZPosReal : lt zero (selection.ofRat hiZ) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr hiZPos
  have loZPosReal : lt zero (selection.ofRat loZ) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff _ _).mpr loZPos
  have invLower : le (Dedekind.div (inverse y) (selection.ofRat hiZ)) (inverse b) := by
    have inv := inverse_le_inverse_of_positive bPos denominator.2.2.2.2.2
    rw [inverse_mul (nonzero_of_positive hiZPosReal) (nonzero_of_positive positive),
      mul_comm, ← div_eq_mul_inverse] at inv
    exact inv
  have invUpper : le (inverse b) (Dedekind.div (inverse y) (selection.ofRat loZ)) := by
    have inv := inverse_le_inverse_of_positive (mul_positive loZPosReal positive)
      denominator.2.2.2.2.1
    rw [inverse_mul (nonzero_of_positive loZPosReal) (nonzero_of_positive positive),
      mul_comm, ← div_eq_mul_inverse] at inv
    exact inv
  have xDivYNonneg : le zero (Dedekind.div x y) := by
    rw [div_eq_mul_inverse]
    exact mul_nonnegative numerator.ideal_nonneg invYPos.1
  refine ⟨loDivPos, loDivLeOne, hiDivGeOne, xDivYNonneg, ?_, ?_⟩
  · have step1 := mul_le_mul_nonnegative_right numerator.2.2.2.2.1 invBPos.1
    have step2 := mul_le_mul_nonnegative_left invLower
      (mul_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt numerator.1))
        numerator.ideal_nonneg)
    have eqLhs : Dedekind.mul (Dedekind.mul (selection.ofRat loA) x)
        (Dedekind.div (inverse y) (selection.ofRat hiZ)) =
        Dedekind.mul (selection.ofRat (loA / hiZ)) (Dedekind.div x y) := by
      rw [ofRat_div, div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse,
        mul_comm (inverse y), mul_mul_mul_comm]
    rw [eqLhs] at step2
    rw [div_eq_mul_inverse]
    exact le_trans step2 step1
  · have step1 := mul_le_mul_nonnegative_right numerator.2.2.2.2.2 invBPos.1
    have step2 := mul_le_mul_nonnegative_left invUpper
      (mul_nonnegative (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr (Rat.le_of_lt numerator.hi_pos))
        numerator.ideal_nonneg)
    have eqRhs : Dedekind.mul (Dedekind.mul (selection.ofRat hiA) x)
        (Dedekind.div (inverse y) (selection.ofRat loZ)) =
        Dedekind.mul (selection.ofRat (hiA / loZ)) (Dedekind.div x y) := by
      rw [ofRat_div, div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse,
        mul_comm (inverse y), mul_mul_mul_comm]
    rw [eqRhs] at step2
    rw [div_eq_mul_inverse]
    exact le_trans step1 step2

/-- Evidence-floor-free division in `LogClose`: log-errors add under `normalize`, requiring
ONLY `0 < y`. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.LogClose.div
    {a b x y : DomainReal} {rA rZ : Rat}
    (numerator : ValueRelations.LogClose rA a x)
    (denominator : ValueRelations.LogClose rZ b y)
    (positive : lt zero y) :
    ValueRelations.LogClose (rA + rZ) (div a b) (div x y) := by
  have bPos : lt zero b := denominator.pos_iff.mpr positive
  have invBPos : lt zero (inverse b) := inverse_of_positive_positive bPos
  have invYPos : lt zero (inverse y) := inverse_of_positive_positive positive
  have expRZPos := Probability.Analysis.exp_positive (selection.ofRat rZ)
  have expNegRZPos := Probability.Analysis.exp_positive (neg (selection.ofRat rZ))
  have invLower : le (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat rZ)))
      (inverse y)) (inverse b) := by
    have inv := inverse_le_inverse_of_positive bPos denominator.2.2.2
    rw [inverse_mul (nonzero_of_positive expRZPos) (nonzero_of_positive positive),
      ← Probability.Analysis.exp_neg] at inv
    exact inv
  have invUpper : le (inverse b)
      (Dedekind.mul (Probability.Analysis.exp (selection.ofRat rZ)) (inverse y)) := by
    have inv := inverse_le_inverse_of_positive (mul_positive expNegRZPos positive)
      denominator.2.2.1
    rw [inverse_mul (nonzero_of_positive expNegRZPos) (nonzero_of_positive positive),
      ← Probability.Analysis.exp_neg, neg_neg] at inv
    exact inv
  have xDivYNonneg : le zero (Dedekind.div x y) := by
    rw [div_eq_mul_inverse]
    exact mul_nonnegative numerator.ideal_nonneg invYPos.1
  refine ⟨Rat.add_nonneg numerator.1 denominator.1, xDivYNonneg, ?_, ?_⟩
  · have step1 := mul_le_mul_nonnegative_right numerator.2.2.1 invBPos.1
    have step2 := mul_le_mul_nonnegative_left invLower
      (mul_nonnegative
        (le_of_lt (Probability.Analysis.exp_positive (neg (selection.ofRat rA))))
        numerator.ideal_nonneg)
    have eqLhs : Dedekind.mul
        (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat rA))) x)
        (Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat rZ))) (inverse y)) =
        Dedekind.mul (Probability.Analysis.exp (neg (selection.ofRat (rA + rZ))))
          (Dedekind.div x y) := by
      rw [ofRat_add, neg_add, Probability.Analysis.exp_add, div_eq_mul_inverse,
        mul_mul_mul_comm]
    rw [eqLhs] at step2
    rw [div_eq_mul_inverse]
    exact le_trans step2 step1
  · have step1 := mul_le_mul_nonnegative_right numerator.2.2.2 invBPos.1
    have step2 := mul_le_mul_nonnegative_left invUpper
      (mul_nonnegative
        (le_of_lt (Probability.Analysis.exp_positive (selection.ofRat rA)))
        numerator.ideal_nonneg)
    have eqRhs : Dedekind.mul
        (Dedekind.mul (Probability.Analysis.exp (selection.ofRat rA)) x)
        (Dedekind.mul (Probability.Analysis.exp (selection.ofRat rZ)) (inverse y)) =
        Dedekind.mul (Probability.Analysis.exp (selection.ofRat (rA + rZ)))
          (Dedekind.div x y) := by
      rw [ofRat_add, Probability.Analysis.exp_add, div_eq_mul_inverse, mul_mul_mul_comm]
    rw [eqRhs] at step2
    rw [div_eq_mul_inverse]
    exact le_trans step1 step2

/-- Floor-free posterior probability additive error from `RatioClose`:
when `0 <= x <= y` and `0 < y`, `x / y` lies in `[0, 1]`, so `RatioClose` directly implies
an additive `RealClose` bound independent of the scale of `y`. -/
@[trust_claim] theorem RatioClose.normalize_additive {a b x y : DomainReal}
    {loA hiA loZ hiZ : Rat}
    (numerator : ValueRelations.RatioClose loA hiA a x)
    (denominator : ValueRelations.RatioClose loZ hiZ b y)
    (subevent : le x y) (positive : lt zero y) :
    ValueRelations.RealClose (max (1 - loA / hiZ) (hiA / loZ - 1)) (div a b) (div x y) := by
  have quotRatio := numerator.div denominator positive
  have belowOne : le (div x y) one := by
    have h := div_le_div_right positive subevent
    rwa [div_eq_mul_inverse y y, mul_inverse_cancel_of_positive positive] at h
  exact quotRatio.toRealClose_unit belowOne

/-- Floor-free posterior probability additive error from `LogClose`:
when `0 <= x <= y`, `0 < y`, and `rA + rZ < 1`, `|a/b - x/y| <= (rA + rZ) / (1 - (rA + rZ))`. -/
@[trust_claim] theorem LogClose.normalize_additive {a b x y : DomainReal} {rA rZ : Rat}
    (numerator : ValueRelations.LogClose rA a x)
    (denominator : ValueRelations.LogClose rZ b y)
    (subevent : le x y) (positive : lt zero y) (small : rA + rZ < 1) :
    ValueRelations.RealClose ((rA + rZ) / (1 - (rA + rZ))) (div a b) (div x y) := by
  have quotLog := numerator.div denominator positive
  have belowOne : le (div x y) one := by
    have h := div_le_div_right positive subevent
    rwa [div_eq_mul_inverse y y, mul_inverse_cancel_of_positive positive] at h
  exact quotLog.toRealClose_unit small belowOne

/-- Wide-weight division law with multiplicative relative rounding error `[rLo, rHi]`. -/
def RatioPairDivisionLaw (numerator denominator : ProfileSemantics.RealWords)
    (output : Storage.WideWeight) (rLo rHi : Rat) : Prop :=
  ∃ a b : Rat,
    numerator.meaning = .finite a ∧
      denominator.meaning = .finite b ∧
      b ≠ 0 ∧
      ValueRelations.ScalarRatioError rLo rHi (.pair output) (selection.ofRat (a / b))

/-- Floor-free `WideWeight` normalization refinement in `RatioClose` mode. -/
@[trust_claim] theorem RatioPairDivisionLaw.refines
    {numerator denominator : ProfileSemantics.RealWords} {output : Storage.WideWeight}
    {loA hiA loZ hiZ rLo rHi : Rat} {x y : DomainReal}
    (law : RatioPairDivisionLaw numerator denominator output rLo rHi)
    (numeratorRelated : ValueRelations.ScalarRatioError loA hiA numerator x)
    (denominatorRelated : ValueRelations.ScalarRatioError loZ hiZ denominator y)
    (positive : lt zero y) :
    ValueRelations.ScalarRatioError (rLo * (loA / hiZ)) (rHi * (hiA / loZ))
      (.pair output) (div x y) := by
  obtain ⟨a, b, aRead, bRead, _nonzero, value, represented, rounded⟩ := law
  have inputs := (numeratorRelated.decoded aRead).div (denominatorRelated.decoded bRead) positive
  rw [ofRat_div] at rounded
  exact ⟨value, represented, rounded.trans inputs⟩

/-- Floor-free `WideWeight` normalization with boundary narrowing to scalar `UInt64`. -/
@[trust_claim] theorem normalize_ratio_with_boundary
    {numerator denominator : ProfileSemantics.RealWords} {quotient : Storage.WideWeight}
    {output : UInt64} {loA hiA loZ hiZ rLo rHi bLo bHi : Rat} {x y : DomainReal}
    (division : RatioPairDivisionLaw numerator denominator quotient rLo rHi)
    (boundary : CombineTrees.RatioNarrowingWitness quotient output bLo bHi)
    (numeratorRelated : ValueRelations.ScalarRatioError loA hiA numerator x)
    (denominatorRelated : ValueRelations.ScalarRatioError loZ hiZ denominator y)
    (positive : lt zero y) :
    ValueRelations.ScalarRatioError (bLo * (rLo * (loA / hiZ))) (bHi * (rHi * (hiA / loZ)))
      (.scalar output) (div x y) :=
  boundary.refines (division.refines numeratorRelated denominatorRelated positive)

/-- Floor-free posterior probability additive error after `WideWeight` normalization and
boundary narrowing (requiring ONLY `0 <= x <= y` and `0 < y`). -/
@[trust_claim] theorem normalize_ratio_posterior_with_boundary
    {numerator denominator : ProfileSemantics.RealWords} {quotient : Storage.WideWeight}
    {output : UInt64} {loA hiA loZ hiZ rLo rHi bLo bHi : Rat} {x y : DomainReal}
    (division : RatioPairDivisionLaw numerator denominator quotient rLo rHi)
    (boundary : CombineTrees.RatioNarrowingWitness quotient output bLo bHi)
    (numeratorRelated : ValueRelations.ScalarRatioError loA hiA numerator x)
    (denominatorRelated : ValueRelations.ScalarRatioError loZ hiZ denominator y)
    (subevent : le x y) (positive : lt zero y) :
    ValueRelations.ScalarError
      (max (1 - bLo * (rLo * (loA / hiZ))) (bHi * (rHi * (hiA / loZ)) - 1))
      (.scalar output) (div x y) := by
  have belowOne : le (div x y) one := by
    have h := div_le_div_right positive subevent
    rwa [div_eq_mul_inverse y y, mul_inverse_cancel_of_positive positive] at h
  exact (normalize_ratio_with_boundary division boundary numeratorRelated denominatorRelated
    positive).toScalarError_unit belowOne

/-- Wide-weight division law with log-ratio rounding error `divisionRadius`. -/
def LogPairDivisionLaw (numerator denominator : ProfileSemantics.RealWords)
    (output : Storage.WideWeight) (divisionRadius : Rat) : Prop :=
  ∃ a b : Rat,
    numerator.meaning = .finite a ∧
      denominator.meaning = .finite b ∧
      b ≠ 0 ∧
      ValueRelations.ScalarLogError divisionRadius (.pair output) (selection.ofRat (a / b))

/-- Floor-free `WideWeight` normalization refinement in `LogClose` mode. -/
@[trust_claim] theorem LogPairDivisionLaw.refines
    {numerator denominator : ProfileSemantics.RealWords} {output : Storage.WideWeight}
    {rA rZ rDiv : Rat} {x y : DomainReal}
    (law : LogPairDivisionLaw numerator denominator output rDiv)
    (numeratorRelated : ValueRelations.ScalarLogError rA numerator x)
    (denominatorRelated : ValueRelations.ScalarLogError rZ denominator y)
    (positive : lt zero y) :
    ValueRelations.ScalarLogError (rDiv + (rA + rZ)) (.pair output) (div x y) := by
  obtain ⟨a, b, aRead, bRead, _nonzero, value, represented, rounded⟩ := law
  have inputs := (numeratorRelated.decoded aRead).div (denominatorRelated.decoded bRead) positive
  rw [ofRat_div] at rounded
  exact ⟨value, represented, rounded.trans inputs⟩

/-- Floor-free `WideWeight` log-ratio normalization with boundary narrowing to scalar `UInt64`. -/
@[trust_claim] theorem normalize_log_with_boundary
    {numerator denominator : ProfileSemantics.RealWords} {quotient : Storage.WideWeight}
    {output : UInt64} {rA rZ rDiv rBoundary : Rat} {x y : DomainReal}
    (division : LogPairDivisionLaw numerator denominator quotient rDiv)
    (boundary : CombineTrees.LogNarrowingWitness quotient output rBoundary)
    (numeratorRelated : ValueRelations.ScalarLogError rA numerator x)
    (denominatorRelated : ValueRelations.ScalarLogError rZ denominator y)
    (positive : lt zero y) :
    ValueRelations.ScalarLogError (rBoundary + (rDiv + (rA + rZ))) (.scalar output) (div x y) :=
  boundary.refines (division.refines numeratorRelated denominatorRelated positive)

/-- Floor-free posterior probability additive error from `LogClose` after narrowing. -/
@[trust_claim] theorem normalize_log_posterior_with_boundary
    {numerator denominator : ProfileSemantics.RealWords} {quotient : Storage.WideWeight}
    {output : UInt64} {rA rZ rDiv rBoundary : Rat} {x y : DomainReal}
    (division : LogPairDivisionLaw numerator denominator quotient rDiv)
    (boundary : CombineTrees.LogNarrowingWitness quotient output rBoundary)
    (numeratorRelated : ValueRelations.ScalarLogError rA numerator x)
    (denominatorRelated : ValueRelations.ScalarLogError rZ denominator y)
    (subevent : le x y) (positive : lt zero y)
    (small : rBoundary + (rDiv + (rA + rZ)) < 1) :
    ValueRelations.ScalarError
      ((rBoundary + (rDiv + (rA + rZ))) / (1 - (rBoundary + (rDiv + (rA + rZ)))))
      (.scalar output) (div x y) := by
  have belowOne : le (div x y) one := by
    have h := div_le_div_right positive subevent
    rwa [div_eq_mul_inverse y y, mul_inverse_cancel_of_positive positive] at h
  exact (normalize_log_with_boundary division boundary numeratorRelated denominatorRelated
    positive).toScalarError_unit small belowOne

end RePPL.Execution.Error.QuotientBounds
