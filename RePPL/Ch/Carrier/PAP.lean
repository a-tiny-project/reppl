module

public import Probability.Analysis.Exponential.Analytic
public import Probability.Analysis.Logarithm.Analytic
public import Probability.Analysis.PAP.Boxes
public import Probability.Analysis.PAP.Measurable
public import Probability.Analysis.PAP.Piecewise
public import Probability.Analysis.Real.PowerSeries.Identity
public import Probability.Analysis.Real.PowerSeries.Reciprocal
public import Probability.Analysis.Sqrt.Analytic
public import Probability.Analysis.Trigonometric.Analytic
public import Probability.Analysis.Arctangent.Analytic
public import Probability.Analysis.Gaussian.Cdf.Logarithm
public import RePPL.Ch.Carrier.PAP.Domain
public import RePPL.Ch.Carrier.PAP.Analytic
public import RePPL.Ch.Carrier.Uniform
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! Every scalar operation is PAP on the reals its operands stand for.

A numeric carrier `ℝ` refined by a domain stands for the reals the domain
holds. The unit stands for the single real zero, so the left arm of a case split
binds a carrier too. A row's operands therefore range over a set of real
vectors, and its meaning there is read back through the result's carrier. A numeric result is the value of a partial PAP map on
exactly that set. A Boolean result splits the set into two c-analytic fibres,
because ωPAP reads `bool` as `1 + 1` and a PAP map into a coproduct is a
c-analytic partition with a PAP map into each summand. Here the summands are
points.

Each row names its pieces, once for every domain its row admits. The clamp
at zero is zero where its operand is negative and the identity elsewhere.
Every other numeric row is one analytic formula on its whole domain: division
takes a divisor its row keeps away from zero, the square root and logarithm
read a positive, `log (1 + x)` reads a real above `-1`, and a widening is the
identity. Each comparison is cut along the line where its operands are equal.
A classifier's result is a sum, which no carrier reads, so it is outside
`Numeric`; its two pieces, cut where its domain begins, serve the fragment's
case split. `log Γ` and the square root of a nonnegative have no PAP lemma
yet.
-/

set_option autoImplicit false

namespace RePPL.Ch.Carrier.PAP

open Probability.Measure
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real.FiniteVector (carrier IsOpen is_open_univ)
open Probability.Analysis.Real.PowerSeries
open Probability.Analysis.PAP

/-! ### Scalar readings -/

/-- The numeric carriers, each standing for a set of reals. -/
inductive Scalar : Syntax.Type.Ty → Type where
  | real (domain : Syntax.Type.Domain) : Scalar (.real domain)
  /-- The unit, standing for the single real zero. -/
  | unit : Scalar (ty% Unit)

namespace Scalar

/-- The real a carrier element stands for. -/
def toReal : {ty : Syntax.Type.Ty} → Scalar ty → ty.denote Base.base → selection.Carrier
  | _, .real _, value => value.val
  | _, .unit, _ => zero

/-- The reals a carrier's elements stand for. -/
def domain : {ty : Syntax.Type.Ty} → Scalar ty → Set selection.Carrier
  | _, .real domain => domain.Holds
  | _, .unit => fun value => value = zero

/-- The carrier element that stands for a real of its domain. -/
def ofReal :
    {ty : Syntax.Type.Ty} →
      (scalar : Scalar ty) →
      (value : selection.Carrier) →
      scalar.domain value →
      ty.denote Base.base
  | _, .real _, value, member => ⟨value, member⟩
  | _, .unit, _, _ => ()

theorem toReal_ofReal {ty : Syntax.Type.Ty} (scalar : Scalar ty) (value : selection.Carrier)
    (member : scalar.domain value) : scalar.toReal (scalar.ofReal value member) = value := by
  cases scalar <;> first | rfl | exact member.symm

/-- A carrier's domain, read at one coordinate, is an analytic set. -/
@[trust_claim] theorem analytic_domain {ty : Syntax.Type.Ty} (scalar : Scalar ty) {dimension : Nat}
    (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => scalar.domain (point coordinate)) := by
  cases scalar with
  | real domain => exact (domain.holds_analytic coordinate).1
  | unit =>
      refine analytic_set_congr (fun point => ?_)
        (analytic_set_inter
          (analytic_set_sublevel (analytic_on_coordinate (is_open_univ dimension) coordinate))
          ((Syntax.Type.Domain.nonneg.holds_analytic coordinate).1))
      constructor
      · rintro ⟨⟨_, upper⟩, lower⟩
        exact le_antisymm upper lower
      · intro vanished
        change point coordinate = zero at vanished
        exact ⟨⟨True.intro, show le (point coordinate) zero from vanished ▸ le_refl zero⟩,
          show le zero (point coordinate) from vanished ▸ le_refl zero⟩

end Scalar

/-- What a row's result is read as: a numeric carrier, or a Boolean. -/
inductive Output : Syntax.Type.Ty → Type where
  | scalar {ty : Syntax.Type.Ty} : Scalar ty → Output ty
  | bool : Output (ty% 𝔹)

/-- What it means for a map read on a set of real vectors to be PAP. A numeric
result is the value of a partial PAP map whose domain is exactly that set. A
Boolean result cuts the set into two c-analytic fibres. -/
@[trust_claim] def Output.PAP {dimension : Nat} {result : Syntax.Type.Ty} :
    Output result →
      (domain : Set (carrier dimension)) →
      ((point : carrier dimension) → domain point → result.denote Base.base) →
      Prop
  | .scalar target, domain, reading =>
      ∃ map : PartialPAP dimension 1,
        map.domain = domain ∧
          ∀ point member, map.totalize point = linePoint (target.toReal (reading point member))
  | .bool, domain, reading =>
      CAnalytic (fun point => ∃ member : domain point, reading point member = true) ∧
        CAnalytic (fun point => ∃ member : domain point, reading point member = false)

/-- The reals a unary row's operand stands for, as one-coordinate vectors. -/
def unaryDomain {operand : Syntax.Type.Ty} (scalar : Scalar operand) : Set (carrier 1) :=
  fun point => scalar.domain (point 0)

/-- The reals a binary row's operands stand for, as two-coordinate vectors. -/
def binaryDomain {left right : Syntax.Type.Ty} (leftScalar : Scalar left)
    (rightScalar : Scalar right) : Set (carrier 2) :=
  fun point => leftScalar.domain (point 0) ∧ rightScalar.domain (point 1)

/-- A unary map read on its operand's reals. -/
def unaryReading {operand result : Syntax.Type.Ty} (scalar : Scalar operand)
    (function : operand.denote Base.base → result.denote Base.base) (point : carrier 1)
    (member : unaryDomain scalar point) : result.denote Base.base :=
  function (scalar.ofReal (point 0) member)

/-- A binary map read on its operands' reals. -/
def binaryReading {left right result : Syntax.Type.Ty} (leftScalar : Scalar left)
    (rightScalar : Scalar right)
    (function : left.denote Base.base → right.denote Base.base → result.denote Base.base)
    (point : carrier 2) (member : binaryDomain leftScalar rightScalar point) :
    result.denote Base.base :=
  function (leftScalar.ofReal (point 0) member.1) (rightScalar.ofReal (point 1) member.2)

theorem binaryDomain_analytic {left right : Syntax.Type.Ty} (leftScalar : Scalar left)
    (rightScalar : Scalar right) : AnalyticSet (binaryDomain leftScalar rightScalar) :=
  analytic_set_inter (leftScalar.analytic_domain 0) (rightScalar.analytic_domain 1)

/-! ### Row shapes -/

/-- A numeric row that one formula, analytic everywhere, computes on its whole
domain. It is a single piece. -/
@[trust_claim] theorem analytic_row_pap {dimension : Nat} {result : Syntax.Type.Ty}
    (target : Scalar result) {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain)
    {reading : (point : carrier dimension) → domain point → result.denote Base.base}
    {formula : carrier dimension → selection.Carrier}
    (formulaAnalytic : AnalyticOn (fun _ => True) formula)
    (agrees : ∀ point member, target.toReal (reading point member) = formula point) :
    (Output.scalar target).PAP domain reading := by
  let representation : PAPRepresentation domain (fun point => linePoint (formula point)) :=
    PAPRepresentation.single domainAnalytic (is_open_univ dimension) (fun _ _ => True.intro)
      (fun _ => formulaAnalytic) (fun _ _ => rfl)
  let map :=
    PartialPAP.ofRepresentation (c_analytic_of_analytic domainAnalytic)
      (fun point => linePoint (target.toReal (reading point.val point.property))) representation
      (fun point => by rw [agrees])
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A numeric row that one formula computes on its whole domain, where the
formula is analytic on an open region around that domain. It is a single
piece. -/
@[trust_claim] theorem region_row_pap {dimension : Nat} {result : Syntax.Type.Ty}
    (target : Scalar result) {domain region : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) (inside : ∀ point, domain point → region point)
    {reading : (point : carrier dimension) → domain point → result.denote Base.base}
    {formula : carrier dimension → selection.Carrier} (formulaAnalytic : AnalyticOn region formula)
    (agrees : ∀ point member, target.toReal (reading point member) = formula point) :
    (Output.scalar target).PAP domain reading := by
  let representation : PAPRepresentation domain (fun point => linePoint (formula point)) :=
    PAPRepresentation.single domainAnalytic formulaAnalytic.left inside (fun _ => formulaAnalytic)
      (fun _ _ => rfl)
  let map :=
    PartialPAP.ofRepresentation (c_analytic_of_analytic domainAnalytic)
      (fun point => linePoint (target.toReal (reading point.val point.property))) representation
      (fun point => by rw [agrees])
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A comparison row is true exactly where its first operand is below its
second. Its fibres are the domain cut by the open half-plane and by the closed
one. -/
@[trust_claim] theorem comparison_row_pap {domain : Set (carrier 2)}
    (domainAnalytic : AnalyticSet domain) {reading : (point : carrier 2) → domain point → Bool}
    (agrees : ∀ point member, reading point member = true ↔ lt (point 0) (point 1)) :
    Output.bool.PAP domain reading := by
  have difference : AnalyticOn (fun _ => True) (fun point : carrier 2 => sub (point 1) (point 0)) :=
    analytic_on_sub (analytic_on_coordinate (is_open_univ 2) 1)
      (analytic_on_coordinate (is_open_univ 2) 0)
  constructor
  · refine c_analytic_congr (fun point => ?_)
      (c_analytic_of_analytic (analytic_set_inter domainAnalytic
        (analytic_set_open (analytic_superlevel_open difference zero))))
    change (domain point ∧ True ∧ lt zero (sub (point 1) (point 0))) ↔ _
    rw [sub_positive_iff]
    constructor
    · rintro ⟨member, _, below⟩
      exact ⟨member, (agrees point member).mpr below⟩
    · rintro ⟨member, holds⟩
      exact ⟨member, True.intro, (agrees point member).mp holds⟩
  · refine c_analytic_congr (fun point => ?_)
      (c_analytic_of_analytic
        (analytic_set_inter domainAnalytic (analytic_set_sublevel difference)))
    change (domain point ∧ True ∧ le (sub (point 1) (point 0)) zero) ↔ _
    have unfolded : le (sub (point 1) (point 0)) zero ↔ ¬lt (point 0) (point 1) := by
      rw [← sub_positive_iff, Probability.Measure.Real.not_lt_iff_le]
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

/-- A widening is the identity on its operand's reals. -/
@[trust_claim] theorem widen_pap {d e : Syntax.Type.Domain} (le : d ≤ e) :
    (Output.scalar (.real e)).PAP (unaryDomain (.real d))
      (unaryReading (.real d) ((Syntax.Core.UnaryOp.widen le).eval Base.base)) :=
  analytic_row_pap (.real e) (Scalar.analytic_domain (.real d) 0) (coordinate_analytic 0)
    (fun _ _ => rfl)

@[trust_claim] theorem neg_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.neg.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    (analytic_on_neg (coordinate_analytic 0)) (fun _ _ => rfl)

/-- The clamp at zero has two pieces: the negative half-line, where it is zero,
and the rest, where it is the identity. -/
@[trust_claim] theorem clamp_pap :
    (Output.scalar (.real .nonneg)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.clamp.eval Base.base)) := by
  have negated : AnalyticOn (fun _ => True) (fun point : carrier 1 => neg (point 0)) :=
    analytic_on_neg (coordinate_analytic 0)
  let clamp := fun point : carrier 1 =>
    linePoint (Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal (point 0)))
  have representation : PAPRepresentation (unaryDomain (.real .all)) clamp := by
    refine PAPRepresentation.split (first := fun point => True ∧ lt zero (neg (point 0)))
      (second := fun point => True ∧ le (neg (point 0)) zero)
      (analytic_set_open (analytic_superlevel_open negated zero)) (analytic_set_sublevel negated) ?_
      ?_ (is_open_univ 1) (is_open_univ 1) (fun _ _ => True.intro) (fun _ _ => True.intro)
      (firstWitness := fun _ => linePoint zero) (secondWitness := fun point => linePoint (point 0))
      (fun _ => analytic_on_constant (is_open_univ 1) zero) (fun _ => coordinate_analytic 0) ?_ ?_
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
      show linePoint (Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal (point 0))) = _
      rw [Probability.Real.NNReal.ofReal_of_not_nonnegative notNonnegative]
      rfl
    · intro point nonnegative
      show linePoint (Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal (point 0))) = _
      rw [Probability.Real.NNReal.toReal_ofReal (neg_nonpositive_iff.mpr nonnegative.2)]
  let map := PartialPAP.ofRepresentation
    (Scalar.analytic_domain (.real .all) 0 |> c_analytic_of_analytic)
    (fun point =>
      linePoint ((Scalar.real .nonneg).toReal (unaryReading (.real .all)
        (Syntax.Core.UnaryOp.clamp.eval Base.base) point.val point.property)))
    representation (fun _ => rfl)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

@[trust_claim] theorem add_pap {d e r : Syntax.Type.Domain}
    (row : Syntax.Type.Domain.addRow d e = some r) :
    (Output.scalar (.real r)).PAP (binaryDomain (.real d) (.real e))
      (binaryReading (.real d) (.real e) ((Syntax.Core.BinaryOp.add row).eval Base.base)) :=
  analytic_row_pap (.real r) (binaryDomain_analytic (.real d) (.real e))
    (analytic_on_add (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

@[trust_claim] theorem mul_pap {d e r : Syntax.Type.Domain}
    (row : Syntax.Type.Domain.mulRow d e = some r) :
    (Output.scalar (.real r)).PAP (binaryDomain (.real d) (.real e))
      (binaryReading (.real d) (.real e) ((Syntax.Core.BinaryOp.mul row).eval Base.base)) :=
  analytic_row_pap (.real r) (binaryDomain_analytic (.real d) (.real e))
    (analytic_on_mul (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

@[trust_claim] theorem sub_pap :
    (Output.scalar (.real .all)).PAP (binaryDomain (.real .all) (.real .all))
      (binaryReading (.real .all) (.real .all) (Syntax.Core.BinaryOp.sub.eval Base.base)) :=
  analytic_row_pap (.real .all) (binaryDomain_analytic (.real .all) (.real .all))
    (analytic_on_sub (coordinate_analytic 0) (coordinate_analytic 1)) (fun _ _ => rfl)

/-- The quotient is analytic where the divisor is not zero, a region around
every divisor a division row admits. -/
private theorem quotient_analytic :
    AnalyticOn (fun point : carrier 2 => point 1 ≠ zero)
      (fun point => mul (point 0) (inverse (point 1))) :=
  analytic_on_mul (analytic_on_coordinate (is_open_nonzero 1) 0)
    (analytic_on_inverse_comp (analytic_on_coordinate (is_open_nonzero 1) 1)
      (fun _ member => member))

@[trust_claim] theorem div_pap {d e r : Syntax.Type.Domain}
    (row : Syntax.Type.Domain.divRow d e = some r) :
    (Output.scalar (.real r)).PAP (binaryDomain (.real d) (.real e))
      (binaryReading (.real d) (.real e) ((Syntax.Core.BinaryOp.div row).eval Base.base)) :=
  region_row_pap (.real r) (binaryDomain_analytic (.real d) (.real e))
    (fun _ member => Syntax.Type.Domain.divRow_nonzero row member.2) quotient_analytic
    (fun _ _ => div_eq_mul_inverse _ _)

@[trust_claim] theorem lt_pap (d : Syntax.Type.Domain) :
    Output.bool.PAP (binaryDomain (.real d) (.real d))
      (binaryReading (.real d) (.real d) ((Syntax.Core.BinaryOp.lt d).eval Base.base)) :=
  comparison_row_pap (binaryDomain_analytic (.real d) (.real d)) (fun point _ => by
    show boolIndicator (fun value => lt value (point 1)) (point 0) = true ↔ _
    exact @decide_eq_true_iff _ (Classical.propDecidable _))

/-- The square root of a positive is one analytic piece on the positive half-line. -/
@[trust_claim] theorem sqrt_pap {r : Syntax.Type.Domain}
    (row : Syntax.Type.Domain.sqrtRow .positive = some r) :
    (Output.scalar (.real r)).PAP (unaryDomain (.real .positive))
      (unaryReading (.real .positive) ((Syntax.Core.UnaryOp.sqrt row).eval Base.base)) :=
  region_row_pap (.real r) (Scalar.analytic_domain (.real .positive) 0) (fun _ member => member)
    Probability.Analysis.analytic_on_sqrt (fun _ _ => rfl)

/-- The exponential is one analytic piece on the whole line. -/
@[trust_claim] theorem exp_pap :
    (Output.scalar (.real .positive)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.exp.eval Base.base)) :=
  analytic_row_pap (.real .positive) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.analytic_on_exp (fun _ _ => rfl)

/-- The logarithm of a positive is one analytic piece on the positive half-line. -/
@[trust_claim] theorem log_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .positive))
      (unaryReading (.real .positive) (Syntax.Core.UnaryOp.log.eval Base.base)) :=
  region_row_pap (.real .all) (Scalar.analytic_domain (.real .positive) 0) (fun _ member => member)
    Probability.Analysis.Logarithm.analytic_on_log (fun _ _ => rfl)

/-- The sine is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem sin_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.sin.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.analytic_on_sin (fun _ _ => rfl)

/-- The cosine is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem cos_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.cos.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.analytic_on_cos (fun _ _ => rfl)

/-- The arctangent is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem atan_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.atan.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.analytic_on_atan (fun _ _ => rfl)

/-- Φ is PAP on the whole line, as one analytic piece read through the unit
interval's inclusion. -/
@[trust_claim] theorem normalCdf_pap :
    (Output.scalar (.real .unitInterval)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.normalCdf.eval Base.base)) :=
  analytic_row_pap (.real .unitInterval) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.Gaussian.analytic_on_cdf (fun _ _ => rfl)

/-- `log Φ` is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem logNormalCdf_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.logNormalCdf.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    Probability.Analysis.Gaussian.analytic_on_logCdf (fun _ _ => rfl)

/-- `tanh` is PAP on the whole line, as one analytic piece. -/
@[trust_claim] theorem tanh_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.tanh.eval Base.base)) :=
  analytic_row_pap (.real .all) (Scalar.analytic_domain (.real .all) 0)
    Smooth.analytic_on_tanh (fun _ _ => rfl)

/-- `logistic` is PAP on the whole line, as one analytic piece read through the unit
interval's inclusion. -/
@[trust_claim] theorem logistic_pap :
    (Output.scalar (.real .unitInterval)).PAP (unaryDomain (.real .all))
      (unaryReading (.real .all) (Syntax.Core.UnaryOp.logistic.eval Base.base)) :=
  analytic_row_pap (.real .unitInterval) (Scalar.analytic_domain (.real .all) 0)
    Smooth.analytic_on_logistic (fun _ _ => rfl)

/-- Above `-1`, `1 + x` is positive. -/
private theorem one_add_positive {value : selection.Carrier}
    (above : lt (selection.ofRat (-1)) value) : lt zero (add (selection.ofRat 1) value) := by
  have shifted := add_lt_add_left (selection.ofRat 1) above
  rwa [← ofRat_add, Rat.add_neg_cancel, ofRat_zero] at shifted

/-- `log (1 + x)` is analytic where `1 + x` is positive: the logarithm composed
with a shift. -/
private theorem log1p_analytic :
    AnalyticOn (fun point : carrier 1 => True ∧ lt zero (add (selection.ofRat 1) (point 0)))
      (fun point =>
        Probability.Analysis.Logarithm.logIntegral (add (selection.ofRat 1) (point 0))) := by
  have shifted : AnalyticOn (fun _ => True)
      (fun point : carrier 1 => add (selection.ofRat 1) (point 0)) :=
    analytic_on_add (analytic_on_constant (is_open_univ 1) _) (coordinate_analytic 0)
  have regionOpen := analytic_superlevel_open shifted zero
  exact analytic_on_comp (inner := fun point _ => add (selection.ofRat 1) (point 0)) regionOpen
    (fun _ =>
      analytic_on_add (analytic_on_constant regionOpen _) (analytic_on_coordinate regionOpen 0))
    Probability.Analysis.Logarithm.analytic_on_log (fun _ member => member.2)

/-- `log (1 + x)` is one analytic piece on the reals above `-1`. -/
@[trust_claim] theorem log1p_pap :
    (Output.scalar (.real .all)).PAP (unaryDomain (.real .aboveMinusOne))
      (unaryReading (.real .aboveMinusOne) (Syntax.Core.UnaryOp.log1p.eval Base.base)) :=
  region_row_pap (.real .all) (Scalar.analytic_domain (.real .aboveMinusOne) 0)
    (fun _ member => ⟨True.intro, one_add_positive member⟩) log1p_analytic (fun _ _ => rfl)

/-! ### The classifiers

A classifier reads a real into its domain where the domain holds it and to the
unit elsewhere. Its two fibres on the line are that domain and the rest, both
c-analytic, and on the first its payload is the coordinate. A case split on a
classifier is then piecewise as a conditional is. -/

/-- The carrier a classifier's right side reads. -/
def _root_.RePPL.Ch.Syntax.Core.UnaryOp.payloadScalar :
    {payload : Syntax.Type.Ty} →
      Syntax.Core.UnaryOp (.real .all) (.sum .unit payload) →
      Scalar payload
  | _, .classify d => .real d

/-- Inside its domain a classifier reads its operand on the right. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.classify_inr {payload : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    {value : (Syntax.Type.Ty.real .all).denote Base.base}
    (member : op.payloadScalar.domain value.val) :
    op.eval Base.base value = .inr (op.payloadScalar.ofReal value.val member) := by
  cases op with
  | classify d => exact Base.classify_of_holds member

/-- Outside its domain a classifier reads the unit on the left. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.classify_inl {payload : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    {value : (Syntax.Type.Ty.real .all).denote Base.base}
    (outside : ¬op.payloadScalar.domain value.val) : op.eval Base.base value = .inl () := by
  cases op with
  | classify d => exact Base.classify_of_not_holds outside

/-- A classifier's two fibres on the line are c-analytic: its domain, and the
rest. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.classify_fibres
    {payload : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload)) :
    CAnalytic (fun point : carrier 1 => op.payloadScalar.domain (point 0)) ∧
      CAnalytic (fun point : carrier 1 => ¬op.payloadScalar.domain (point 0)) := by
  cases op with
  | classify d => exact ⟨c_analytic_of_analytic (d.holds_analytic 0).1, (d.holds_analytic 0).2⟩

/-- A classifier is piecewise in two pieces, as a comparison row is. Its tag
is `inr` exactly on its domain and `inl` on the rest, so both fibres are
c-analytic. On its domain its payload is the operand itself, which is the
coordinate and so a single analytic piece. -/
@[trust_claim] theorem classify_pap (d : Syntax.Type.Domain) :
    Output.bool.PAP (unaryDomain (.real .all))
        (unaryReading (.real .all) fun value =>
          ((Syntax.Core.UnaryOp.classify d).eval Base.base value).isRight) ∧
      (Output.scalar (.real d)).PAP (unaryDomain (.real d))
        (fun point member => (Scalar.real d).ofReal (point 0) member) ∧
      ∀ point (member : unaryDomain (.real d) point),
        (Syntax.Core.UnaryOp.classify d).eval Base.base
            ((Scalar.real .all).ofReal (point 0) True.intro) =
          .inr ((Scalar.real d).ofReal (point 0) member) := by
  obtain ⟨inside, outside⟩ := (Syntax.Core.UnaryOp.classify d).classify_fibres
  refine ⟨⟨?_, ?_⟩,
    analytic_row_pap (.real d) (Scalar.analytic_domain (.real d) 0) (coordinate_analytic 0)
      (fun _ _ => rfl),
    fun point member => Base.classify_of_holds member⟩
  · refine c_analytic_congr (fun point => ?_) inside
    constructor
    · intro holds
      refine ⟨True.intro, ?_⟩
      show (Base.classify d.Holds (point 0)).isRight = true
      rw [Base.classify_of_holds (holds := d.Holds) holds]
      rfl
    · rintro ⟨_, holds⟩
      refine Classical.byContradiction fun notHolds => ?_
      change (Base.classify d.Holds (point 0)).isRight = true at holds
      rw [Base.classify_of_not_holds (holds := d.Holds) notHolds] at holds
      cases holds
  · refine c_analytic_congr (fun point => ?_) outside
    constructor
    · intro notHolds
      refine ⟨True.intro, ?_⟩
      show (Base.classify d.Holds (point 0)).isRight = false
      rw [Base.classify_of_not_holds (holds := d.Holds) notHolds]
      rfl
    · rintro ⟨_, holds⟩ inside
      change (Base.classify d.Holds (point 0)).isRight = false at holds
      rw [Base.classify_of_holds (holds := d.Holds) inside] at holds
      cases holds

/-! ### Dispatch -/

/-- Whether a unary row reads its operand through a real carrier, as a row of
the fragment. `lgamma` reads a positive and the square root of a nonnegative
reads a nonnegative, but both stay outside: no PAP lemma covers them yet. A
classifier's result is a sum, which no carrier reads, so it stays outside too;
the fragment reads it only as a case split's scrutinee. -/
def _root_.RePPL.Ch.Syntax.Core.UnaryOp.Numeric :
    {operand result : Syntax.Type.Ty} → Syntax.Core.UnaryOp operand result → Prop
  | _, _, .natToReal => False
  | _, _, .natFloor => False
  | _, _, .lgamma => False
  | _, _, .classify _ => False
  | _, _, .sqrt (d := d) _ => d = .positive
  | _, _, _ => True

/-- The carrier a numeric unary row's operand is read through. -/
def _root_.RePPL.Ch.Syntax.Core.UnaryOp.operandScalar :
    {operand result : Syntax.Type.Ty} →
      (op : Syntax.Core.UnaryOp operand result) →
      op.Numeric →
      Scalar operand
  | _, _, .widen (d := d) _, _ => .real d
  | _, _, .clamp, _ => .real .all
  | _, _, .sqrt (d := d) _, _ => .real d
  | _, _, .exp, _ => .real .all
  | _, _, .log, _ => .real .positive
  | _, _, .log1p, _ => .real .aboveMinusOne
  | _, _, .neg, _ | _, _, .sin, _ | _, _, .cos, _ | _, _, .atan, _ => .real .all
  | _, _, .normalCdf, _ | _, _, .logNormalCdf, _ | _, _, .tanh, _ | _, _, .logistic, _ => .real .all
  | _, _, .natToReal, numeric | _, _, .natFloor, numeric | _, _, .lgamma, numeric =>
      False.elim numeric
  | _, _, .classify _, numeric => False.elim numeric

/-- The reading of a unary row's result. -/
def _root_.RePPL.Ch.Syntax.Core.UnaryOp.output :
    {operand result : Syntax.Type.Ty} →
      (op : Syntax.Core.UnaryOp operand result) →
      op.Numeric →
      Output result
  | _, _, .widen (e := e) _, _ => .scalar (.real e)
  | _, _, .clamp, _ => .scalar (.real .nonneg)
  | _, _, .sqrt (r := r) _, _ => .scalar (.real r)
  | _, _, .exp, _ => .scalar (.real .positive)
  | _, _, .log, _ | _, _, .log1p, _ => .scalar (.real .all)
  | _, _, .neg, _ | _, _, .sin, _ | _, _, .cos, _ | _, _, .atan, _ => .scalar (.real .all)
  | _, _, .normalCdf, _ => .scalar (.real .unitInterval)
  | _, _, .logNormalCdf, _ => .scalar (.real .all)
  | _, _, .tanh, _ => .scalar (.real .all)
  | _, _, .logistic, _ => .scalar (.real .unitInterval)
  | _, _, .natToReal, numeric | _, _, .natFloor, numeric | _, _, .lgamma, numeric =>
      False.elim numeric
  | _, _, .classify _, numeric => False.elim numeric

/-- Whether a binary row reads its operands through real carriers. The rows of
naturals do not: their operands are naturals, which no scalar carrier reads. -/
def _root_.RePPL.Ch.Syntax.Core.BinaryOp.Numeric :
    {left right result : Syntax.Type.Ty} → Syntax.Core.BinaryOp left right result → Prop
  | _, _, _, .natEq | _, _, _, .natAdd | _, _, _, .natSub | _, _, _, .natMul | _, _, _, .natDiv | _, _, _, .natMod | _, _, _, .natLt => False
  | _, _, _, _ => True

/-- The carrier a binary row's first operand is read through. -/
def _root_.RePPL.Ch.Syntax.Core.BinaryOp.leftScalar :
    {left right result : Syntax.Type.Ty} →
      (op : Syntax.Core.BinaryOp left right result) →
      op.Numeric →
      Scalar left
  | _, _, _, .add (d := d) _, _ | _, _, _, .mul (d := d) _, _ | _, _, _, .div (d := d) _, _ =>
      .real d
  | _, _, _, .sub, _ => .real .all
  | _, _, _, .lt d, _ => .real d
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natMul, numeric
  | _, _, _, .natDiv, numeric
  | _, _, _, .natMod, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- The carrier a binary row's second operand is read through. -/
def _root_.RePPL.Ch.Syntax.Core.BinaryOp.rightScalar :
    {left right result : Syntax.Type.Ty} →
      (op : Syntax.Core.BinaryOp left right result) →
      op.Numeric →
      Scalar right
  | _, _, _, .add (e := e) _, _ | _, _, _, .mul (e := e) _, _ | _, _, _, .div (e := e) _, _ =>
      .real e
  | _, _, _, .sub, _ => .real .all
  | _, _, _, .lt d, _ => .real d
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natMul, numeric
  | _, _, _, .natDiv, numeric
  | _, _, _, .natMod, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- The reading of a binary row's result. -/
def _root_.RePPL.Ch.Syntax.Core.BinaryOp.output :
    {left right result : Syntax.Type.Ty} →
      (op : Syntax.Core.BinaryOp left right result) →
      op.Numeric →
      Output result
  | _, _, _, .add (r := r) _, _ | _, _, _, .mul (r := r) _, _ | _, _, _, .div (r := r) _, _ =>
      .scalar (.real r)
  | _, _, _, .sub, _ => .scalar (.real .all)
  | _, _, _, .lt _, _ => .bool
  | _, _, _, .natEq, numeric | _, _, _, .natAdd, numeric | _, _, _, .natSub, numeric
  | _, _, _, .natMul, numeric
  | _, _, _, .natDiv, numeric
  | _, _, _, .natMod, numeric
  | _, _, _, .natLt, numeric => False.elim numeric

/-- Every numeric unary row is PAP on its operand's reals, by the lemma of its row. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.UnaryOp.pap {operand result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp operand result) (numeric : op.Numeric) :
    (op.output numeric).PAP (unaryDomain (op.operandScalar numeric))
      (unaryReading (op.operandScalar numeric) (op.eval Base.base)) := by
  cases op with
  | widen le => exact widen_pap le
  | clamp => exact clamp_pap
  | sqrt row =>
      change _ = _ at numeric
      subst numeric
      exact sqrt_pap row
  | exp => exact exp_pap
  | log => exact log_pap
  | log1p => exact log1p_pap
  | neg => exact neg_pap
  | sin => exact sin_pap
  | cos => exact cos_pap
  | atan => exact atan_pap
  | normalCdf => exact normalCdf_pap
  | logNormalCdf => exact logNormalCdf_pap
  | tanh => exact tanh_pap
  | logistic => exact logistic_pap
  | natToReal | natFloor | lgamma | classify => exact False.elim numeric

/-- Every numeric binary row is PAP on its operands' reals, by the lemma of its row. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.BinaryOp.pap {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result) (numeric : op.Numeric) :
    (op.output numeric).PAP (binaryDomain (op.leftScalar numeric) (op.rightScalar numeric))
      (binaryReading (op.leftScalar numeric) (op.rightScalar numeric) (op.eval Base.base)) := by
  cases op with
  | natEq | natAdd | natSub | natMul | natDiv | natMod | natLt => exact False.elim numeric
  | add row => exact add_pap row
  | mul row => exact mul_pap row
  | sub => exact sub_pap
  | div row => exact div_pap row
  | lt d => exact lt_pap d

end RePPL.Ch.Carrier.PAP
