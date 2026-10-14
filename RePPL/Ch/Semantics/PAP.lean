import Problib.Analysis.Exponential.Analytic
import Problib.Analysis.Logarithm.Analytic
import Problib.Analysis.PAP.Boxes
import Problib.Analysis.PAP.Measurable
import Problib.Analysis.PAP.Piecewise
import Problib.Analysis.Real.PowerSeries.Identity
import Problib.Analysis.Real.PowerSeries.Reciprocal
import Problib.Analysis.Sqrt.Analytic
import Problib.Analysis.Trigonometric.Analytic
import Problib.Analysis.Arctangent.Analytic
import RePPL.Ch.Semantics.Analytic
import RePPL.Ch.Semantics.Uniform
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Every scalar operation is PAP on the reals its operands stand for.

A numeric carrier stands for a set of reals: all of them, the nonnegative
ones, the positive ones, or the unit interval. A row's operands therefore
range over a set of real vectors, and its meaning there is read back through
the result's carrier. A numeric result is the value of a partial PAP map on
exactly that set. A Boolean result splits the set into two c-analytic fibres,
because ωPAP reads `bool` as `1 + 1` and a PAP map into a coproduct is a
c-analytic partition with a PAP map into each summand. Here the summands are
points.

Each row names its pieces. Totalized division is analytic off the line where
the divisor vanishes and zero on it. The clamp at zero is zero where its
operand is negative and the identity elsewhere. Every other numeric row is one
analytic formula on its whole domain, and each comparison is cut along the
line where its operands are equal. The exponential and π library calls are one
analytic piece each on the whole line. The logarithm and square root calls are
two pieces each: the positive half-line, where they are analytic, and the rest,
where they are zero.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real.FiniteVector (carrier IsOpen is_open_univ)
open Problib.Analysis.Real.PowerSeries
open Problib.Analysis.PAP

/-! ### Pins on the continuous base -/

theorem base_intervalToReal :
    base.intervalToReal = fun value : Problib.Measure.Real.UnitInterval => value.val := rfl

theorem base_toNNReal : base.toNNReal = Problib.Real.NNReal.ofReal := rfl

theorem base_nnrealToReal : base.nnrealToReal = Problib.Real.NNReal.toReal := rfl

theorem base_positiveToReal :
    base.positiveToReal = fun value : { value : selection.Carrier // lt zero value } =>
      value.val := rfl

theorem base_positiveToNNReal :
    base.positiveToNNReal = fun value : { value : selection.Carrier // lt zero value } =>
      ⟨value.val, value.property.left⟩ := rfl

theorem base_intervalToNNReal :
    base.intervalToNNReal = fun value : Problib.Measure.Real.UnitInterval =>
      ⟨value.val, value.property.left⟩ := rfl

theorem base_realNeg : base.realNeg = neg := rfl

theorem base_realAdd : base.realAdd = add := rfl

theorem base_realSub : base.realSub = sub := rfl

theorem base_realMul : base.realMul = mul := rfl

theorem base_realDiv : base.realDiv = div := rfl

theorem base_nnrealAdd : base.nnrealAdd = Problib.Real.NNReal.add := rfl

theorem base_nnrealMul : base.nnrealMul = Problib.Real.NNReal.mul := rfl

theorem base_realLt : base.realLt = fun left right =>
    boolIndicator (fun value => lt value right) left := rfl

theorem base_intervalLt : base.intervalLt = fun left right =>
    Problib.Measure.Real.unitThreshold right left := rfl

/-! ### Scalar readings -/

/-- The numeric carriers, each standing for a set of reals. -/
inductive Scalar : Ty → Type where
  | real : Scalar (ty% ℝ)
  | nnreal : Scalar (ty% ℝ≥0)
  | positive : Scalar (ty% ℝ>0)
  | unitInterval : Scalar (ty% 𝕀)

namespace Scalar

/-- The real a carrier element stands for. -/
def toReal : {ty : Ty} → Scalar ty → ty.denote base → selection.Carrier
  | _, .real, value => value
  | _, .nnreal, value => Problib.Real.NNReal.toReal value
  | _, .positive, value => value.val
  | _, .unitInterval, value => value.val

/-- The reals a carrier's elements stand for. -/
def domain : {ty : Ty} → Scalar ty → Set selection.Carrier
  | _, .real => Set.univ
  | _, .nnreal => fun value => le zero value
  | _, .positive => fun value => lt zero value
  | _, .unitInterval => Problib.Measure.Real.unitSet

/-- The carrier element that stands for a real of its domain. -/
def ofReal : {ty : Ty} → (scalar : Scalar ty) → (value : selection.Carrier) →
    scalar.domain value → ty.denote base
  | _, .real, value, _ => value
  | _, .nnreal, value, member => ⟨value, member⟩
  | _, .positive, value, member => ⟨value, member⟩
  | _, .unitInterval, value, member => ⟨value, member⟩

theorem toReal_ofReal {ty : Ty} (scalar : Scalar ty) (value : selection.Carrier)
    (member : scalar.domain value) : scalar.toReal (scalar.ofReal value member) = value := by
  cases scalar <;> rfl

private theorem nonnegative_analytic {dimension : Nat} (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => le zero (point coordinate)) :=
  analytic_set_congr
    (fun _ => ⟨fun below => neg_nonpositive_iff.mpr below.2,
      fun above => ⟨True.intro, neg_nonpositive_iff.mp above⟩⟩)
    (analytic_set_sublevel
      (analytic_on_neg (analytic_on_coordinate (is_open_univ dimension) coordinate)))

/-- A carrier's domain, read at one coordinate, is an analytic set. -/
@[trust_claim] theorem analytic_domain {ty : Ty} (scalar : Scalar ty) {dimension : Nat}
    (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => scalar.domain (point coordinate)) := by
  cases scalar with
  | real => exact analytic_set_univ dimension
  | nnreal => exact nonnegative_analytic coordinate
  | positive =>
      exact analytic_set_congr (fun _ => ⟨fun above => above.2, fun above => ⟨True.intro, above⟩⟩)
        (analytic_set_open (analytic_superlevel_open
          (analytic_on_coordinate (is_open_univ dimension) coordinate) zero))
  | unitInterval =>
      refine analytic_set_congr (fun point => ?_) (analytic_set_inter
        (nonnegative_analytic coordinate)
        (analytic_set_sublevel (analytic_on_sub
          (analytic_on_coordinate (is_open_univ dimension) coordinate)
          (analytic_on_constant (is_open_univ dimension) one))))
      change (le zero (point coordinate) ∧ (True ∧ le (sub (point coordinate) one) zero)) ↔
        le zero (point coordinate) ∧ le (point coordinate) one
      rw [← neg_sub one (point coordinate), ← neg_nonpositive_iff]
      constructor
      · rintro ⟨lower, _, upper⟩
        have shifted := (add_le_add_right_iff (shift := point coordinate)).mpr upper
        rw [zero_add, sub_add_cancel] at shifted
        exact ⟨lower, shifted⟩
      · rintro ⟨lower, upper⟩
        exact ⟨lower, True.intro, sub_nonnegative upper⟩

end Scalar

/-- What a row's result is read as: a numeric carrier, or a Boolean. -/
inductive Output : Ty → Type where
  | scalar {ty : Ty} : Scalar ty → Output ty
  | bool : Output (ty% 𝔹)

/-- What it means for a map read on a set of real vectors to be PAP. A numeric
result is the value of a partial PAP map whose domain is exactly that set. A
Boolean result cuts the set into two c-analytic fibres. -/
@[trust_claim] def Output.PAP {dimension : Nat} {result : Ty} :
    Output result → (domain : Set (carrier dimension)) →
      ((point : carrier dimension) → domain point → result.denote base) → Prop
  | .scalar target, domain, reading =>
      ∃ map : PartialPAP dimension 1, map.domain = domain ∧
        ∀ point member, map.totalize point = linePoint (target.toReal (reading point member))
  | .bool, domain, reading =>
      CAnalytic (fun point => ∃ member : domain point, reading point member = true) ∧
        CAnalytic (fun point => ∃ member : domain point, reading point member = false)

/-- The reals a unary row's operand stands for, as one-coordinate vectors. -/
def unaryDomain {operand : Ty} (scalar : Scalar operand) : Set (carrier 1) :=
  fun point => scalar.domain (point 0)

/-- The reals a binary row's operands stand for, as two-coordinate vectors. -/
def binaryDomain {left right : Ty} (leftScalar : Scalar left) (rightScalar : Scalar right) :
    Set (carrier 2) :=
  fun point => leftScalar.domain (point 0) ∧ rightScalar.domain (point 1)

/-- A unary map read on its operand's reals. -/
def unaryReading {operand result : Ty} (scalar : Scalar operand)
    (function : operand.denote base → result.denote base) (point : carrier 1)
    (member : unaryDomain scalar point) : result.denote base :=
  function (scalar.ofReal (point 0) member)

/-- A binary map read on its operands' reals. -/
def binaryReading {left right result : Ty} (leftScalar : Scalar left)
    (rightScalar : Scalar right) (function : left.denote base → right.denote base → result.denote base)
    (point : carrier 2) (member : binaryDomain leftScalar rightScalar point) :
    result.denote base :=
  function (leftScalar.ofReal (point 0) member.1) (rightScalar.ofReal (point 1) member.2)

theorem binaryDomain_analytic {left right : Ty} (leftScalar : Scalar left)
    (rightScalar : Scalar right) : AnalyticSet (binaryDomain leftScalar rightScalar) :=
  analytic_set_inter (leftScalar.analytic_domain 0) (rightScalar.analytic_domain 1)

/-! ### Row shapes -/

/-- A numeric row that one formula, analytic everywhere, computes on its whole
domain. It is a single piece. -/
@[trust_claim] theorem analytic_row_pap {dimension : Nat} {result : Ty} (target : Scalar result)
    {domain : Set (carrier dimension)} (domainAnalytic : AnalyticSet domain)
    {reading : (point : carrier dimension) → domain point → result.denote base}
    {formula : carrier dimension → selection.Carrier}
    (formulaAnalytic : AnalyticOn (fun _ => True) formula)
    (agrees : ∀ point member, target.toReal (reading point member) = formula point) :
    (Output.scalar target).PAP domain reading := by
  let representation : PAPRepresentation domain (fun point => linePoint (formula point)) :=
    PAPRepresentation.single domainAnalytic (is_open_univ dimension) (fun _ _ => True.intro)
      (fun _ => formulaAnalytic) (fun _ _ => rfl)
  let map := PartialPAP.ofRepresentation (c_analytic_of_analytic domainAnalytic)
    (fun point => linePoint (target.toReal (reading point.val point.property)))
    representation (fun point => by rw [agrees])
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A numeric row that one formula computes on its whole domain, where the
formula is analytic on an open region around that domain. It is a single
piece. -/
@[trust_claim] theorem region_row_pap {dimension : Nat} {result : Ty} (target : Scalar result)
    {domain region : Set (carrier dimension)} (domainAnalytic : AnalyticSet domain)
    (inside : ∀ point, domain point → region point)
    {reading : (point : carrier dimension) → domain point → result.denote base}
    {formula : carrier dimension → selection.Carrier}
    (formulaAnalytic : AnalyticOn region formula)
    (agrees : ∀ point member, target.toReal (reading point member) = formula point) :
    (Output.scalar target).PAP domain reading := by
  let representation : PAPRepresentation domain (fun point => linePoint (formula point)) :=
    PAPRepresentation.single domainAnalytic formulaAnalytic.left inside
      (fun _ => formulaAnalytic) (fun _ _ => rfl)
  let map := PartialPAP.ofRepresentation (c_analytic_of_analytic domainAnalytic)
    (fun point => linePoint (target.toReal (reading point.val point.property)))
    representation (fun point => by rw [agrees])
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A comparison row is true exactly where its first operand is below its
second. Its fibres are the domain cut by the open half-plane and by the closed
one. -/
@[trust_claim] theorem comparison_row_pap {domain : Set (carrier 2)} (domainAnalytic : AnalyticSet domain)
    {reading : (point : carrier 2) → domain point → Bool}
    (agrees : ∀ point member, reading point member = true ↔ lt (point 0) (point 1)) :
    Output.bool.PAP domain reading := by
  have difference : AnalyticOn (fun _ => True)
      (fun point : carrier 2 => sub (point 1) (point 0)) :=
    analytic_on_sub (analytic_on_coordinate (is_open_univ 2) 1)
      (analytic_on_coordinate (is_open_univ 2) 0)
  constructor
  · refine c_analytic_congr (fun point => ?_) (c_analytic_of_analytic
      (analytic_set_inter domainAnalytic
        (analytic_set_open (analytic_superlevel_open difference zero))))
    change (domain point ∧ True ∧ lt zero (sub (point 1) (point 0))) ↔ _
    rw [sub_positive_iff]
    constructor
    · rintro ⟨member, _, below⟩
      exact ⟨member, (agrees point member).mpr below⟩
    · rintro ⟨member, holds⟩
      exact ⟨member, True.intro, (agrees point member).mp holds⟩
  · refine c_analytic_congr (fun point => ?_) (c_analytic_of_analytic
      (analytic_set_inter domainAnalytic (analytic_set_sublevel difference)))
    change (domain point ∧ True ∧ le (sub (point 1) (point 0)) zero) ↔ _
    have unfolded : le (sub (point 1) (point 0)) zero ↔ ¬lt (point 0) (point 1) := by
      rw [← sub_positive_iff, Problib.Measure.Real.not_lt_iff_le]
    rw [unfolded]
    constructor
    · rintro ⟨member, _, notBelow⟩
      refine ⟨member, ?_⟩
      cases holds : reading point member
      · rfl
      · exact False.elim (notBelow ((agrees point member).mp holds))
    · rintro ⟨member, holds⟩
      refine ⟨member, True.intro, fun below => ?_⟩
      have isTrue := (agrees point member).mpr below
      rw [holds] at isTrue
      exact Bool.false_ne_true isTrue

/-! ### Rows -/

private theorem coordinate_analytic {dimension : Nat} (coordinate : Fin dimension) :
    AnalyticOn (fun _ => True) (fun point : carrier dimension => point coordinate) :=
  analytic_on_coordinate (is_open_univ dimension) coordinate

@[trust_claim] theorem intervalToReal_pap :
    (Output.scalar .real).PAP (unaryDomain .unitInterval)
      (unaryReading .unitInterval (UnaryOp.intervalToReal.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .unitInterval 0) (coordinate_analytic 0)
    (fun _ _ => by
      show base.intervalToReal _ = _
      rw [base_intervalToReal]
      rfl)

@[trust_claim] theorem nnrealToReal_pap :
    (Output.scalar .real).PAP (unaryDomain .nnreal)
      (unaryReading .nnreal (UnaryOp.nnrealToReal.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .nnreal 0) (coordinate_analytic 0)
    (fun _ _ => by
      show base.nnrealToReal _ = _
      rw [base_nnrealToReal]
      rfl)

@[trust_claim] theorem positiveToReal_pap :
    (Output.scalar .real).PAP (unaryDomain .positive)
      (unaryReading .positive (UnaryOp.positiveToReal.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .positive 0) (coordinate_analytic 0)
    (fun _ _ => by
      show base.positiveToReal _ = _
      rw [base_positiveToReal]
      rfl)

@[trust_claim] theorem positiveToNNReal_pap :
    (Output.scalar .nnreal).PAP (unaryDomain .positive)
      (unaryReading .positive (UnaryOp.positiveToNNReal.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .positive 0) (coordinate_analytic 0)
    (fun _ _ => by
      show Problib.Real.NNReal.toReal (base.positiveToNNReal _) = _
      rw [base_positiveToNNReal]
      rfl)

@[trust_claim] theorem intervalToNNReal_pap :
    (Output.scalar .nnreal).PAP (unaryDomain .unitInterval)
      (unaryReading .unitInterval (UnaryOp.intervalToNNReal.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .unitInterval 0) (coordinate_analytic 0)
    (fun _ _ => by
      show Problib.Real.NNReal.toReal (base.intervalToNNReal _) = _
      rw [base_intervalToNNReal]
      rfl)

@[trust_claim] theorem realNeg_pap :
    (Output.scalar .real).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.realNeg.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0)
    (analytic_on_neg (coordinate_analytic 0))
    (fun _ _ => by
      show base.realNeg _ = _
      rw [base_realNeg]
      rfl)

/-- The clamp at zero has two pieces: the negative half-line, where it is zero,
and the rest, where it is the identity. -/
@[trust_claim] theorem toNNReal_pap :
    (Output.scalar .nnreal).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.toNNReal.eval base)) := by
  have negated : AnalyticOn (fun _ => True) (fun point : carrier 1 => neg (point 0)) :=
    analytic_on_neg (coordinate_analytic 0)
  let clamp := fun point : carrier 1 =>
    linePoint (Problib.Real.NNReal.toReal (base.toNNReal (point 0)))
  have representation : PAPRepresentation (unaryDomain .real) clamp := by
    refine PAPRepresentation.split
      (first := fun point => True ∧ lt zero (neg (point 0)))
      (second := fun point => True ∧ le (neg (point 0)) zero)
      (analytic_set_open (analytic_superlevel_open negated zero))
      (analytic_set_sublevel negated) ?_ ?_ (is_open_univ 1) (is_open_univ 1)
      (fun _ _ => True.intro) (fun _ _ => True.intro)
      (firstWitness := fun _ => linePoint zero)
      (secondWitness := fun point => linePoint (point 0))
      (fun _ => analytic_on_constant (is_open_univ 1) zero)
      (fun _ => coordinate_analytic 0) ?_ ?_
    · intro point positive nonpositive
      exact lt_irrefl zero (lt_of_lt_of_le positive.2 nonpositive.2)
    · intro point
      constructor
      · intro _
        rcases lt_trichotomy zero (neg (point 0)) with positive | equal | negative
        · exact Or.inl ⟨True.intro, positive⟩
        · exact Or.inr ⟨True.intro, by rw [← equal]; exact le_refl zero⟩
        · exact Or.inr ⟨True.intro, le_of_lt negative⟩
      · intro _
        exact True.intro
    · intro point negative
      have notNonnegative : ¬le zero (point 0) := fun nonnegative =>
        lt_irrefl zero (lt_of_lt_of_le negative.2 (neg_nonpositive_iff.mp nonnegative))
      show linePoint (Problib.Real.NNReal.toReal (base.toNNReal (point 0))) = _
      rw [base_toNNReal, Problib.Real.NNReal.ofReal_of_not_nonnegative notNonnegative]
      rfl
    · intro point nonnegative
      show linePoint (Problib.Real.NNReal.toReal (base.toNNReal (point 0))) = _
      rw [base_toNNReal,
        Problib.Real.NNReal.toReal_ofReal (neg_nonpositive_iff.mpr nonnegative.2)]
  let map := PartialPAP.ofRepresentation (Scalar.analytic_domain .real 0 |> c_analytic_of_analytic)
    (fun point => linePoint (Scalar.nnreal.toReal
      (unaryReading .real (UnaryOp.toNNReal.eval base) point.val point.property)))
    representation (fun _ => rfl)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

@[trust_claim] theorem realAdd_pap :
    (Output.scalar .real).PAP (binaryDomain .real .real)
      (binaryReading .real .real (BinaryOp.realAdd.eval base)) :=
  analytic_row_pap .real (binaryDomain_analytic .real .real)
    (analytic_on_add (coordinate_analytic 0) (coordinate_analytic 1))
    (fun _ _ => by
      show base.realAdd _ _ = _
      rw [base_realAdd]
      rfl)

@[trust_claim] theorem realSub_pap :
    (Output.scalar .real).PAP (binaryDomain .real .real)
      (binaryReading .real .real (BinaryOp.realSub.eval base)) :=
  analytic_row_pap .real (binaryDomain_analytic .real .real)
    (analytic_on_sub (coordinate_analytic 0) (coordinate_analytic 1))
    (fun _ _ => by
      show base.realSub _ _ = _
      rw [base_realSub]
      rfl)

@[trust_claim] theorem realMul_pap :
    (Output.scalar .real).PAP (binaryDomain .real .real)
      (binaryReading .real .real (BinaryOp.realMul.eval base)) :=
  analytic_row_pap .real (binaryDomain_analytic .real .real)
    (analytic_on_mul (coordinate_analytic 0) (coordinate_analytic 1))
    (fun _ _ => by
      show base.realMul _ _ = _
      rw [base_realMul]
      rfl)

@[trust_claim] theorem nnrealAdd_pap :
    (Output.scalar .nnreal).PAP (binaryDomain .nnreal .nnreal)
      (binaryReading .nnreal .nnreal (BinaryOp.nnrealAdd.eval base)) :=
  analytic_row_pap .nnreal (binaryDomain_analytic .nnreal .nnreal)
    (analytic_on_add (coordinate_analytic 0) (coordinate_analytic 1))
    (fun _ _ => by
      show Problib.Real.NNReal.toReal (base.nnrealAdd _ _) = _
      rw [base_nnrealAdd, Problib.Real.NNReal.toReal_add]
      rfl)

@[trust_claim] theorem nnrealMul_pap :
    (Output.scalar .nnreal).PAP (binaryDomain .nnreal .nnreal)
      (binaryReading .nnreal .nnreal (BinaryOp.nnrealMul.eval base)) :=
  analytic_row_pap .nnreal (binaryDomain_analytic .nnreal .nnreal)
    (analytic_on_mul (coordinate_analytic 0) (coordinate_analytic 1))
    (fun _ _ => by
      show Problib.Real.NNReal.toReal (base.nnrealMul _ _) = _
      rw [base_nnrealMul, Problib.Real.NNReal.toReal_mul]
      rfl)

/-- Totalized division has two pieces: the open set where the divisor is not
zero, where it is the analytic quotient, and the line where the divisor is
zero, where it is zero. -/
@[trust_claim] theorem realDiv_pap :
    (Output.scalar .real).PAP (binaryDomain .real .real)
      (binaryReading .real .real (BinaryOp.realDiv.eval base)) := by
  have divisorNonzero := is_open_nonzero (dimension := 2) 1
  let quotient := fun point : carrier 2 => linePoint (base.realDiv (point 0) (point 1))
  have representation : PAPRepresentation (binaryDomain .real .real) quotient := by
    refine PAPRepresentation.split
      (first := fun point => point 1 ≠ zero)
      (second := Set.inter (fun point => True ∧ le (point 1) zero)
        (fun point => True ∧ le (neg (point 1)) zero))
      (analytic_set_open divisorNonzero)
      (analytic_set_inter (analytic_set_sublevel (coordinate_analytic 1))
        (analytic_set_sublevel (analytic_on_neg (coordinate_analytic 1))))
      ?_ ?_ divisorNonzero (is_open_univ 2) (fun _ member => member)
      (fun _ _ => True.intro)
      (firstWitness := fun point => linePoint (mul (point 0) (inverse (point 1))))
      (secondWitness := fun _ => linePoint zero)
      (fun _ => analytic_on_mul (analytic_on_coordinate divisorNonzero 0)
        (analytic_on_inverse_comp (analytic_on_coordinate divisorNonzero 1)
          (fun _ member => member)))
      (fun _ => analytic_on_constant (is_open_univ 2) zero) ?_ ?_
    · intro point nonzero onLine
      exact nonzero (le_antisymm onLine.1.2 (neg_nonpositive_iff.mpr onLine.2.2))
    · intro point
      constructor
      · intro _
        classical
        by_cases vanished : point 1 = zero
        · refine Or.inr ⟨⟨True.intro, ?_⟩, ⟨True.intro, ?_⟩⟩
          · rw [vanished]
            exact le_refl zero
          · rw [vanished, neg_zero]
            exact le_refl zero
        · exact Or.inl vanished
      · intro _
        exact ⟨True.intro, True.intro⟩
    · intro point _
      show linePoint (base.realDiv (point 0) (point 1)) = _
      rw [base_realDiv, div_eq_mul_inverse]
    · intro point onLine
      have vanished : point 1 = zero :=
        le_antisymm onLine.1.2 (neg_nonpositive_iff.mpr onLine.2.2)
      show linePoint (base.realDiv (point 0) (point 1)) = _
      rw [base_realDiv, vanished, div_zero]
  let map := PartialPAP.ofRepresentation
    (c_analytic_of_analytic (binaryDomain_analytic .real .real))
    (fun point => linePoint (Scalar.real.toReal
      (binaryReading .real .real (BinaryOp.realDiv.eval base) point.val point.property)))
    representation (fun _ => rfl)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

@[trust_claim] theorem realLt_pap :
    Output.bool.PAP (binaryDomain .real .real)
      (binaryReading .real .real (BinaryOp.realLt.eval base)) :=
  comparison_row_pap (binaryDomain_analytic .real .real) (fun point _ => by
    show base.realLt (point 0) (point 1) = true ↔ _
    rw [base_realLt]
    exact @decide_eq_true_iff _ (Classical.propDecidable _))

@[trust_claim] theorem intervalLt_pap :
    Output.bool.PAP (binaryDomain .unitInterval .unitInterval)
      (binaryReading .unitInterval .unitInterval (BinaryOp.intervalLt.eval base)) :=
  comparison_row_pap (binaryDomain_analytic .unitInterval .unitInterval) (fun point _ => by
    show base.intervalLt _ _ = true ↔ _
    rw [base_intervalLt]
    exact @decide_eq_true_iff _ (Classical.propDecidable _))

/-! ### Library calls -/

/-- The exponential call is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem realFunction_exp_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (realFunction .exp)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0) Problib.Analysis.analytic_on_exp
    (fun _ _ => rfl)

/-- The π call is PAP on the whole line, as one constant piece. -/
@[trust_claim] theorem realFunction_pi_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (realFunction .pi)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0)
    (analytic_on_constant (is_open_univ 1) Problib.Analysis.pi) (fun _ _ => rfl)

/-- A call that is analytic on the positive half-line and zero off it is PAP on
the whole line, in two pieces: the positive half-line, where it is its analytic
formula, and the rest, where it is zero. -/
@[trust_claim] theorem positive_analytic_row_pap {function : selection.Carrier → selection.Carrier}
    (analytic : AnalyticOn (fun point : carrier 1 => lt zero (point 0))
      (fun point => function (point 0)))
    (vanishes : ∀ value, le value zero → function value = zero) :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real function) := by
  let reading := fun point : carrier 1 => linePoint (function (point 0))
  have representation : PAPRepresentation (unaryDomain .real) reading := by
    refine PAPRepresentation.split
      (first := fun point => True ∧ lt zero (point 0))
      (second := fun point => True ∧ le (point 0) zero)
      (analytic_set_open (analytic_superlevel_open (coordinate_analytic 0) zero))
      (analytic_set_sublevel (coordinate_analytic 0)) ?_ ?_ analytic.left (is_open_univ 1)
      (fun _ member => member.2) (fun _ _ => True.intro)
      (firstWitness := reading)
      (secondWitness := fun _ => linePoint zero)
      (fun _ => analytic)
      (fun _ => analytic_on_constant (is_open_univ 1) zero) (fun _ _ => rfl) ?_
    · intro point positive nonpositive
      exact lt_irrefl zero (lt_of_lt_of_le positive.2 nonpositive.2)
    · intro point
      constructor
      · intro _
        rcases lt_trichotomy zero (point 0) with positive | equal | negative
        · exact Or.inl ⟨True.intro, positive⟩
        · exact Or.inr ⟨True.intro, by rw [← equal]; exact le_refl zero⟩
        · exact Or.inr ⟨True.intro, le_of_lt negative⟩
      · intro _
        exact True.intro
    · intro point nonpositive
      show linePoint (function (point 0)) = _
      rw [vanishes _ nonpositive.2]
  let map := PartialPAP.ofRepresentation (Scalar.analytic_domain .real 0 |> c_analytic_of_analytic)
    (fun point => linePoint (Scalar.real.toReal
      (unaryReading .real function point.val point.property)))
    representation (fun _ => rfl)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- The logarithm call is PAP on the whole line, in two pieces: the positive
half-line, where it is the logarithm, and the rest, where it is zero. -/
@[trust_claim] theorem realFunction_log_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (realFunction .log)) :=
  positive_analytic_row_pap Problib.Analysis.Logarithm.analytic_on_log realFunction_log_nonpositive

/-- The square root call is PAP on the whole line, in two pieces: the positive
half-line, where it is `exp (log x / 2)`, and the rest, where it is zero. -/
@[trust_claim] theorem realFunction_sqrt_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (realFunction .sqrt)) :=
  positive_analytic_row_pap Problib.Analysis.analytic_on_sqrt realFunction_sqrt_nonpositive

@[trust_claim] theorem positiveAdd_pap :
    (Output.scalar .positive).PAP (binaryDomain .positive .positive)
      (binaryReading .positive .positive (BinaryOp.positiveAdd.eval base)) :=
  analytic_row_pap .positive (binaryDomain_analytic .positive .positive)
    (analytic_on_add (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

/-- A positive plus a nonnegative is the sum of the two coordinates, analytic
everywhere. -/
@[trust_claim] theorem positiveAddNNReal_pap :
    (Output.scalar .positive).PAP (binaryDomain .positive .nnreal)
      (binaryReading .positive .nnreal (BinaryOp.positiveAddNNReal.eval base)) :=
  analytic_row_pap .positive (binaryDomain_analytic .positive .nnreal)
    (analytic_on_add (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

@[trust_claim] theorem positiveMul_pap :
    (Output.scalar .positive).PAP (binaryDomain .positive .positive)
      (binaryReading .positive .positive (BinaryOp.positiveMul.eval base)) :=
  analytic_row_pap .positive (binaryDomain_analytic .positive .positive)
    (analytic_on_mul (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

/-- The quotient by a positive divisor is analytic where the divisor is not
zero, a region around every positive divisor. -/
private theorem quotient_analytic :
    AnalyticOn (fun point : carrier 2 => point 1 ≠ zero)
      (fun point => mul (point 0) (inverse (point 1))) :=
  analytic_on_mul (analytic_on_coordinate (is_open_nonzero 1) 0)
    (analytic_on_inverse_comp (analytic_on_coordinate (is_open_nonzero 1) 1)
      (fun _ member => member))

private theorem positive_nonzero {value : selection.Carrier} (positive : lt zero value) :
    value ≠ zero :=
  fun vanished => lt_irrefl zero (vanished ▸ positive)

@[trust_claim] theorem positiveDiv_pap :
    (Output.scalar .positive).PAP (binaryDomain .positive .positive)
      (binaryReading .positive .positive (BinaryOp.positiveDiv.eval base)) :=
  region_row_pap .positive (binaryDomain_analytic .positive .positive)
    (fun _ member => positive_nonzero member.2) quotient_analytic
    (fun _ _ => div_eq_mul_inverse _ _)

@[trust_claim] theorem realDivPositive_pap :
    (Output.scalar .real).PAP (binaryDomain .real .positive)
      (binaryReading .real .positive (BinaryOp.realDivPositive.eval base)) :=
  region_row_pap .real (binaryDomain_analytic .real .positive)
    (fun _ member => positive_nonzero member.2) quotient_analytic
    (fun _ _ => div_eq_mul_inverse _ _)

/-- The positive square root is one analytic piece on the positive half-line. -/
@[trust_claim] theorem positiveSqrt_pap :
    (Output.scalar .positive).PAP (unaryDomain .positive)
      (unaryReading .positive (UnaryOp.positiveSqrt.eval base)) :=
  region_row_pap .positive (Scalar.analytic_domain .positive 0) (fun _ member => member)
    Problib.Analysis.analytic_on_sqrt (fun _ _ => rfl)

@[trust_claim] theorem expPositive_pap :
    (Output.scalar .positive).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.expPositive.eval base)) :=
  analytic_row_pap .positive (Scalar.analytic_domain .real 0) Problib.Analysis.analytic_on_exp
    (fun _ _ => rfl)

/-- The logarithm of a positive is one analytic piece on the positive half-line. -/
theorem logPositive_pap :
    (Output.scalar .real).PAP (unaryDomain .positive)
      (unaryReading .positive (UnaryOp.logPositive.eval base)) :=
  region_row_pap .real (Scalar.analytic_domain .positive 0) (fun _ member => member)
    Problib.Analysis.Logarithm.analytic_on_log (fun _ _ => rfl)

/-- The sine is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem sin_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (UnaryOp.sin.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0) Problib.Analysis.analytic_on_sin
    (fun _ _ => rfl)

/-- The cosine is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem cos_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (UnaryOp.cos.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0) Problib.Analysis.analytic_on_cos
    (fun _ _ => rfl)

/-- The arctangent is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem atan_pap :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (UnaryOp.atan.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0) Problib.Analysis.analytic_on_atan
    (fun _ _ => rfl)

/-- Φ is PAP on the whole line, as one analytic piece read through the unit
interval's inclusion. -/
@[trust_claim] theorem normalCdf_pap :
    (Output.scalar .unitInterval).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.normalCdf.eval base)) :=
  analytic_row_pap .unitInterval (Scalar.analytic_domain .real 0)
    Problib.Analysis.Gaussian.analytic_on_cdf (fun _ _ => rfl)

/-- `log Φ` is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem logNormalCdf_pap :
    (Output.scalar .real).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.logNormalCdf.eval base)) :=
  analytic_row_pap .real (Scalar.analytic_domain .real 0)
    Problib.Analysis.Gaussian.analytic_on_logCdf (fun _ _ => rfl)

/-- `log (1 + x)` is PAP on the whole line, in two pieces: the open half-line
where `1 + x` is positive, where it is the logarithm after a translation, and
the rest, where it is zero. -/
@[trust_claim] theorem log1p_pap :
    (Output.scalar .real).PAP (unaryDomain .real)
      (unaryReading .real (UnaryOp.log1p.eval base)) := by
  let shift := fun point : carrier 1 => add (selection.ofRat 1) (point 0)
  have shifted : AnalyticOn (fun _ => True) shift :=
    analytic_on_add (analytic_on_constant (is_open_univ 1) _) (coordinate_analytic 0)
  have positive := analytic_superlevel_open shifted zero
  have logged : AnalyticOn (fun point => True ∧ lt zero (shift point))
      (fun point => Problib.Analysis.Logarithm.logIntegral (shift point)) :=
    analytic_on_comp (inner := fun point _ => shift point) positive
      (fun _ => analytic_on_open_subset shifted positive fun _ _ => True.intro)
      Problib.Analysis.Logarithm.analytic_on_log fun _ member => member.2
  let reading := fun point : carrier 1 => linePoint (base.log1p (point 0))
  have representation : PAPRepresentation (unaryDomain .real) reading := by
    refine PAPRepresentation.split
      (first := fun point => True ∧ lt zero (shift point))
      (second := fun point => True ∧ le (shift point) zero)
      (analytic_set_open positive) (analytic_set_sublevel shifted) ?_ ?_ positive
      (is_open_univ 1) (fun _ member => member) (fun _ _ => True.intro)
      (firstWitness := reading)
      (secondWitness := fun _ => linePoint zero)
      (fun _ => logged) (fun _ => analytic_on_constant (is_open_univ 1) zero)
      (fun _ _ => rfl) ?_
    · intro point above atMost
      exact lt_irrefl zero (lt_of_lt_of_le above.2 atMost.2)
    · intro point
      constructor
      · intro _
        rcases lt_trichotomy zero (shift point) with above | equal | below
        · exact Or.inl ⟨True.intro, above⟩
        · exact Or.inr ⟨True.intro, by rw [← equal]; exact le_refl zero⟩
        · exact Or.inr ⟨True.intro, le_of_lt below⟩
      · intro _
        exact True.intro
    · intro point atMost
      show linePoint (Problib.Analysis.Logarithm.logIntegral (shift point)) = _
      rw [Problib.Analysis.Logarithm.log_of_nonpositive _ atMost.2]
  let map := PartialPAP.ofRepresentation (Scalar.analytic_domain .real 0 |> c_analytic_of_analytic)
    (fun point => linePoint (Scalar.real.toReal
      (unaryReading .real (UnaryOp.log1p.eval base) point.val point.property)))
    representation (fun _ => rfl)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-! ### The guard -/

/-- The guard is piecewise in two pieces, as a comparison row is. Its tag is
`inr` exactly on the open half-line above zero and `inl` on the closed one
below it, so both fibres are c-analytic. On the upper fibre its payload is the
operand itself, read as a positive, which is the coordinate and so a single
analytic piece. The guard's result is a sum, which no numeric carrier reads, so
the row stays outside the numeric fragment and this lemma states its two pieces
for a fragment that cases on sums. -/
@[trust_claim] theorem toPositive_pap :
    Output.bool.PAP (unaryDomain .real)
        (unaryReading .real fun value => (UnaryOp.toPositive.eval base value).isRight) ∧
      (Output.scalar .positive).PAP (unaryDomain .positive)
        (fun point member => Scalar.positive.ofReal (point 0) member) ∧
      ∀ point (member : unaryDomain .positive point),
        UnaryOp.toPositive.eval base (point 0) = .inr (Scalar.positive.ofReal (point 0) member) := by
  have coordinate := coordinate_analytic (dimension := 1) 0
  refine ⟨⟨?_, ?_⟩, analytic_row_pap .positive (Scalar.analytic_domain .positive 0) coordinate
    (fun _ _ => rfl), fun point member => toPositive_of_positive member⟩
  · refine c_analytic_congr (fun point => ?_) (c_analytic_of_analytic
      (analytic_set_open (analytic_superlevel_open coordinate zero)))
    constructor
    · rintro ⟨_, above⟩
      refine ⟨True.intro, ?_⟩
      show (toPositive (point 0)).isRight = true
      rw [toPositive_of_positive above]
      rfl
    · rintro ⟨_, holds⟩
      refine ⟨True.intro, Classical.byContradiction fun notAbove => ?_⟩
      have read : toPositive (point 0) = .inl () := toPositive_of_not_positive notAbove
      change (toPositive (point 0)).isRight = true at holds
      rw [read] at holds
      cases holds
  · refine c_analytic_congr (fun point => ?_) (c_analytic_of_analytic
      (analytic_set_sublevel coordinate))
    constructor
    · rintro ⟨_, below⟩
      refine ⟨True.intro, ?_⟩
      show (toPositive (point 0)).isRight = false
      rw [toPositive_of_not_positive (Problib.Measure.Real.not_lt_iff_le.mpr below)]
      rfl
    · rintro ⟨_, holds⟩
      refine ⟨True.intro, Problib.Measure.Real.not_lt_iff_le.mp fun above => ?_⟩
      change (toPositive (point 0)).isRight = false at holds
      rw [toPositive_of_positive above] at holds
      cases holds

/-! ### Dispatch -/

/-- Whether a unary row reads its operand through a real carrier, as a row of
the fragment. `lgamma` reads a positive, but stays outside: no PAP lemma covers
it yet. -/
def _root_.RePPL.Ch.UnaryOp.Numeric : {operand result : Ty} → UnaryOp operand result → Prop
  | _, _, .natToReal => False
  | _, _, .natFloor => False
  | _, _, .lgamma => False
  | _, _, .toPositive => False
  | _, _, _ => True

/-- The carrier a numeric unary row's operand is read through. -/
def _root_.RePPL.Ch.UnaryOp.operandScalar : {operand result : Ty} →
    (op : UnaryOp operand result) → op.Numeric → Scalar operand
  | _, _, .natToReal, numeric => False.elim numeric
  | _, _, .natFloor, numeric => False.elim numeric
  | _, _, .intervalToReal, _ => .unitInterval
  | _, _, .toNNReal, _ => .real
  | _, _, .nnrealToReal, _ => .nnreal
  | _, _, .positiveToReal, _ => .positive
  | _, _, .positiveToNNReal, _ => .positive
  | _, _, .intervalToNNReal, _ => .unitInterval
  | _, _, .realNeg, _ => .real
  | _, _, .positiveSqrt, _ => .positive
  | _, _, .expPositive, _ => .real
  | _, _, .logPositive, _ => .positive
  | _, _, .log1p, _ | _, _, .sin, _ | _, _, .cos, _ | _, _, .atan, _ => .real
  | _, _, .normalCdf, _ | _, _, .logNormalCdf, _ => .real
  | _, _, .lgamma, numeric | _, _, .toPositive, numeric => False.elim numeric

/-- The reading of a unary row's result. -/
def _root_.RePPL.Ch.UnaryOp.output : {operand result : Ty} →
    (op : UnaryOp operand result) → op.Numeric → Output result
  | _, _, .natToReal, numeric => False.elim numeric
  | _, _, .natFloor, numeric => False.elim numeric
  | _, _, .intervalToReal, _ => .scalar .real
  | _, _, .toNNReal, _ => .scalar .nnreal
  | _, _, .nnrealToReal, _ => .scalar .real
  | _, _, .positiveToReal, _ => .scalar .real
  | _, _, .positiveToNNReal, _ => .scalar .nnreal
  | _, _, .intervalToNNReal, _ => .scalar .nnreal
  | _, _, .realNeg, _ => .scalar .real
  | _, _, .positiveSqrt, _ => .scalar .positive
  | _, _, .expPositive, _ => .scalar .positive
  | _, _, .logPositive, _ => .scalar .real
  | _, _, .log1p, _ | _, _, .sin, _ | _, _, .cos, _ | _, _, .atan, _ => .scalar .real
  | _, _, .normalCdf, _ => .scalar .unitInterval
  | _, _, .logNormalCdf, _ => .scalar .real
  | _, _, .lgamma, numeric | _, _, .toPositive, numeric => False.elim numeric

/-- Whether a binary row reads its operands through real carriers. The rows of
naturals do not: their operands are naturals, which no scalar carrier reads. -/
def _root_.RePPL.Ch.BinaryOp.Numeric : {left right result : Ty} → BinaryOp left right result → Prop
  | _, _, _, .natEq | _, _, _, .natAdd | _, _, _, .natSub | _, _, _, .natLt => False
  | _, _, _, _ => True

/-- The carrier a binary row's first operand is read through. -/
def _root_.RePPL.Ch.BinaryOp.leftScalar : {left right result : Ty} →
    (op : BinaryOp left right result) → op.Numeric → Scalar left
  | _, _, _, .intervalLt, _ => .unitInterval
  | _, _, _, .realAdd, _ => .real
  | _, _, _, .realMul, _ => .real
  | _, _, _, .realSub, _ => .real
  | _, _, _, .realDiv, _ => .real
  | _, _, _, .realLt, _ => .real
  | _, _, _, .nnrealAdd, _ => .nnreal
  | _, _, _, .nnrealMul, _ => .nnreal
  | _, _, _, .positiveAdd, _ => .positive
  | _, _, _, .positiveAddNNReal, _ => .positive
  | _, _, _, .positiveMul, _ => .positive
  | _, _, _, .positiveDiv, _ => .positive
  | _, _, _, .realDivPositive, _ => .real
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- The carrier a binary row's second operand is read through. -/
def _root_.RePPL.Ch.BinaryOp.rightScalar : {left right result : Ty} →
    (op : BinaryOp left right result) → op.Numeric → Scalar right
  | _, _, _, .intervalLt, _ => .unitInterval
  | _, _, _, .realAdd, _ => .real
  | _, _, _, .realMul, _ => .real
  | _, _, _, .realSub, _ => .real
  | _, _, _, .realDiv, _ => .real
  | _, _, _, .realLt, _ => .real
  | _, _, _, .nnrealAdd, _ => .nnreal
  | _, _, _, .nnrealMul, _ => .nnreal
  | _, _, _, .positiveAdd, _ => .positive
  | _, _, _, .positiveAddNNReal, _ => .nnreal
  | _, _, _, .positiveMul, _ => .positive
  | _, _, _, .positiveDiv, _ => .positive
  | _, _, _, .realDivPositive, _ => .positive
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- The reading of a binary row's result. -/
def _root_.RePPL.Ch.BinaryOp.output : {left right result : Ty} →
    (op : BinaryOp left right result) → op.Numeric → Output result
  | _, _, _, .intervalLt, _ => .bool
  | _, _, _, .realAdd, _ => .scalar .real
  | _, _, _, .realMul, _ => .scalar .real
  | _, _, _, .realSub, _ => .scalar .real
  | _, _, _, .realDiv, _ => .scalar .real
  | _, _, _, .realLt, _ => .bool
  | _, _, _, .nnrealAdd, _ => .scalar .nnreal
  | _, _, _, .nnrealMul, _ => .scalar .nnreal
  | _, _, _, .positiveAdd, _ => .scalar .positive
  | _, _, _, .positiveAddNNReal, _ => .scalar .positive
  | _, _, _, .positiveMul, _ => .scalar .positive
  | _, _, _, .positiveDiv, _ => .scalar .positive
  | _, _, _, .realDivPositive, _ => .scalar .real
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- Every numeric unary row is PAP on its operand's reals, by the lemma of its row. -/
@[trust_claim] theorem _root_.RePPL.Ch.UnaryOp.pap {operand result : Ty} (op : UnaryOp operand result)
    (numeric : op.Numeric) :
    (op.output numeric).PAP (unaryDomain (op.operandScalar numeric))
      (unaryReading (op.operandScalar numeric) (op.eval base)) := by
  cases op with
  | natToReal => exact False.elim numeric
  | natFloor => exact False.elim numeric
  | intervalToReal => exact intervalToReal_pap
  | toNNReal => exact toNNReal_pap
  | nnrealToReal => exact nnrealToReal_pap
  | positiveToReal => exact positiveToReal_pap
  | positiveToNNReal => exact positiveToNNReal_pap
  | intervalToNNReal => exact intervalToNNReal_pap
  | realNeg => exact realNeg_pap
  | positiveSqrt => exact positiveSqrt_pap
  | expPositive => exact expPositive_pap
  | logPositive => exact logPositive_pap
  | log1p => exact log1p_pap
  | sin => exact sin_pap
  | cos => exact cos_pap
  | atan => exact atan_pap
  | normalCdf => exact normalCdf_pap
  | logNormalCdf => exact logNormalCdf_pap
  | lgamma | toPositive => exact False.elim numeric

/-- Every library call is PAP on the whole line, by the lemma of its call. -/
@[trust_claim] theorem _root_.RePPL.Ch.RealFunction.pap (function : RealFunction) :
    (Output.scalar .real).PAP (unaryDomain .real) (unaryReading .real (realFunction function)) := by
  cases function with
  | exp => exact realFunction_exp_pap
  | log => exact realFunction_log_pap
  | sqrt => exact realFunction_sqrt_pap
  | pi => exact realFunction_pi_pap

/-- Every numeric binary row is PAP on its operands' reals, by the lemma of its row. -/
@[trust_claim] theorem _root_.RePPL.Ch.BinaryOp.pap {left right result : Ty} (op : BinaryOp left right result)
    (numeric : op.Numeric) :
    (op.output numeric).PAP (binaryDomain (op.leftScalar numeric) (op.rightScalar numeric))
      (binaryReading (op.leftScalar numeric) (op.rightScalar numeric) (op.eval base)) := by
  cases op with
  | natEq | natAdd | natSub | natLt => exact False.elim numeric
  | intervalLt => exact intervalLt_pap
  | realAdd => exact realAdd_pap
  | realMul => exact realMul_pap
  | realSub => exact realSub_pap
  | realDiv => exact realDiv_pap
  | realLt => exact realLt_pap
  | nnrealAdd => exact nnrealAdd_pap
  | nnrealMul => exact nnrealMul_pap
  | positiveAdd => exact positiveAdd_pap
  | positiveAddNNReal => exact positiveAddNNReal_pap
  | positiveMul => exact positiveMul_pap
  | positiveDiv => exact positiveDiv_pap
  | realDivPositive => exact realDivPositive_pap

end RePPL.Ch.Semantics
