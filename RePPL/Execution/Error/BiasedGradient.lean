module

public import RePPL.Execution.Probability.Coupling
public import RePPL.Execution.Error.ChoirPass
public import RePPL.Inference.ADEV.Reverse.Request
meta import Trust.Claim

@[expose] public section

/-! # Orthogonal `β`-Biased `ADEV` Gradient Bridge and Biased-SGD Corollary

Connects ideal reverse-mode `ADEV` unbiased gradient guarantees
(`LineUnbiasedGradientAnswer`, `UnbiasedGradientAnswer`, and `GradientAnswer`
from `RePPL.Inference.ADEV.Reverse.Request`) orthogonally to finite-precision
`(ε, δ)`-couplings (`RePPL.Execution.Probability.Coupling.ApproxCoupled`):

* Given an ideal unbiased gradient program `G` at parameter `θ` and an
  `(ε_g, M_g, δ)`-coupled compiled execution of `G`, every coordinate of the
  compiled estimator's expectation differs from the true derivative by at most
  `β = ε_g + M_g * δ`, every directional pairing differs by at most
  `β * ‖v‖_1`, and the `L2` bias vector satisfies `‖b(θ)‖_2^2 ≤ d * β^2`.
* Under standard `L`-smoothness, step size `0 < η ≤ 1 / L`, bias `‖b_t‖_2^2 ≤ β_sq`,
  and stochastic noise variance `E[‖ξ_t‖_2^2] ≤ σ^2`, biased SGD enters the
  stationary neighborhood
  `(1 / T) ∑_{t<T} E[‖∇f(θ_t)‖_2^2] ≤ 2 (f_0 - f_*) / (η T) + β_sq + L η σ^2`,
  specializing directly to `β_sq = d * (ε_g + M_g * δ)^2`.
-/

set_option autoImplicit false

namespace RePPL.Execution.Error.BiasedGradient

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Domain
open RePPL.Execution.Observation RePPL.Execution.Probability.Coupling
open RePPL.Execution.Error.ValueRelations
open RePPL.Inference.ADEV.Reverse RePPL.Inference.ADEV.Reverse.Request
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Real
open Probability.Real.Construction Probability.Real.Construction.Dedekind
open Probability.Analysis.Real

/-! ### Finite-Dimensional Vector Norms and Algebraic Identities -/

/-- `L1` norm `∑_i |v_i|` on `FiniteVector.carrier dimension`. -/
noncomputable def l1Norm : {dimension : Nat} → FiniteVector.carrier dimension → DomainReal
  | 0, _ => zero
  | _ + 1, v =>
      add (l1Norm (fun i => v i.castSucc)) (abs (v (Fin.last _)))

/-- Squared Euclidean norm `‖v‖_2^2 = ⟨v, v⟩ = ∑_i v_i^2`. -/
noncomputable def sqNorm {dimension : Nat} (v : FiniteVector.carrier dimension) : DomainReal :=
  FiniteVector.dotVector v v

private theorem mul_self_nonneg (x : DomainReal) : le zero (mul x x) := by
  cases le_total zero x with
  | inl h => exact mul_nonnegative h h
  | inr h =>
      have hNeg : le zero (neg x) := by
        have s := add_le_add h (le_refl (neg x))
        rwa [add_neg, zero_add] at s
      have hMul := mul_nonnegative hNeg hNeg
      rwa [neg_mul, mul_neg, neg_neg] at hMul

private theorem add_add_add_comm (a b c d : DomainReal) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]

/-- `L1` norm is always nonnegative. -/
theorem l1Norm_nonneg : {dimension : Nat} → (v : FiniteVector.carrier dimension) →
    le zero (l1Norm v)
  | 0, _ => le_refl zero
  | _ + 1, _ => add_nonnegative (l1Norm_nonneg _) (abs_nonnegative _)

/-- Squared Euclidean norm is always nonnegative. -/
theorem sqNorm_nonneg : {dimension : Nat} → (v : FiniteVector.carrier dimension) →
    le zero (sqNorm v)
  | 0, _ => le_refl zero
  | _ + 1, _ => add_nonnegative (sqNorm_nonneg _) (mul_self_nonneg _)

/-- Commutativity of `FiniteVector.dotVector`. -/
theorem dotVector_comm : {dimension : Nat} →
    (u v : FiniteVector.carrier dimension) →
    FiniteVector.dotVector u v = FiniteVector.dotVector v u
  | 0, _, _ => rfl
  | _ + 1, u, v => by
      show add (FiniteVector.dotVector (fun i => u i.castSucc) (fun i => v i.castSucc))
          (mul (u (Fin.last _)) (v (Fin.last _))) =
        add (FiniteVector.dotVector (fun i => v i.castSucc) (fun i => u i.castSucc))
          (mul (v (Fin.last _)) (u (Fin.last _)))
      rw [dotVector_comm, mul_comm]

/-- Left additivity of `FiniteVector.dotVector`. -/
theorem dotVector_add_left : {dimension : Nat} →
    (u v w : FiniteVector.carrier dimension) →
    FiniteVector.dotVector (FiniteVector.addVector u v) w =
      add (FiniteVector.dotVector u w) (FiniteVector.dotVector v w)
  | 0, _, _, _ => (add_zero zero).symm
  | _ + 1, u, v, w => by
      show add (FiniteVector.dotVector (FiniteVector.addVector (fun i => u i.castSucc) (fun i => v i.castSucc))
            (fun i => w i.castSucc))
          (mul (add (u (Fin.last _)) (v (Fin.last _))) (w (Fin.last _))) =
        add (add (FiniteVector.dotVector (fun i => u i.castSucc) (fun i => w i.castSucc))
            (mul (u (Fin.last _)) (w (Fin.last _))))
          (add (FiniteVector.dotVector (fun i => v i.castSucc) (fun i => w i.castSucc))
            (mul (v (Fin.last _)) (w (Fin.last _))))
      rw [dotVector_add_left, add_mul, add_add_add_comm]

/-- Right additivity of `FiniteVector.dotVector`. -/
theorem dotVector_add_right {dimension : Nat}
    (u v w : FiniteVector.carrier dimension) :
    FiniteVector.dotVector u (FiniteVector.addVector v w) =
      add (FiniteVector.dotVector u v) (FiniteVector.dotVector u w) := by
  rw [dotVector_comm, dotVector_add_left, dotVector_comm v u, dotVector_comm w u]

/-- Left subtraction of `FiniteVector.dotVector`. -/
theorem dotVector_sub_left : {dimension : Nat} →
    (u v w : FiniteVector.carrier dimension) →
    FiniteVector.dotVector (FiniteVector.subVector u v) w =
      sub (FiniteVector.dotVector u w) (FiniteVector.dotVector v w)
  | 0, _, _, _ => (sub_self zero).symm
  | _ + 1, u, v, w => by
      show add (FiniteVector.dotVector (FiniteVector.subVector (fun i => u i.castSucc) (fun i => v i.castSucc))
            (fun i => w i.castSucc))
          (mul (sub (u (Fin.last _)) (v (Fin.last _))) (w (Fin.last _))) =
        sub (add (FiniteVector.dotVector (fun i => u i.castSucc) (fun i => w i.castSucc))
            (mul (u (Fin.last _)) (w (Fin.last _))))
          (add (FiniteVector.dotVector (fun i => v i.castSucc) (fun i => w i.castSucc))
            (mul (v (Fin.last _)) (w (Fin.last _))))
      rw [dotVector_sub_left, sub_mul, add_sub_add_comm]

/-- Left scalar multiplication of `FiniteVector.dotVector`. -/
theorem dotVector_scale_left : {dimension : Nat} →
    (c : DomainReal) → (u v : FiniteVector.carrier dimension) →
    FiniteVector.dotVector (FiniteVector.scaleVector c u) v =
      mul c (FiniteVector.dotVector u v)
  | 0, c, _, _ => (mul_zero c).symm
  | _ + 1, c, u, v => by
      show add (FiniteVector.dotVector (FiniteVector.scaleVector c (fun i => u i.castSucc))
            (fun i => v i.castSucc))
          (mul (mul c (u (Fin.last _))) (v (Fin.last _))) =
        mul c (add (FiniteVector.dotVector (fun i => u i.castSucc) (fun i => v i.castSucc))
            (mul (u (Fin.last _)) (v (Fin.last _))))
      rw [dotVector_scale_left, mul_add, mul_assoc]

/-- Right scalar multiplication of `FiniteVector.dotVector`. -/
theorem dotVector_scale_right {dimension : Nat}
    (c : DomainReal) (u v : FiniteVector.carrier dimension) :
    FiniteVector.dotVector u (FiniteVector.scaleVector c v) =
      mul c (FiniteVector.dotVector u v) := by
  rw [dotVector_comm, dotVector_scale_left, dotVector_comm]

/-- Squared Euclidean norm expansion: `‖u + v‖^2 = ‖u‖^2 + 2 ⟨u, v⟩ + ‖v‖^2`. -/
theorem sqNorm_add_expand {dimension : Nat} (u v : FiniteVector.carrier dimension) :
    sqNorm (FiniteVector.addVector u v) =
      add (add (sqNorm u) (mul (selection.ofRat 2) (FiniteVector.dotVector u v))) (sqNorm v) := by
  unfold sqNorm
  rw [dotVector_add_left, dotVector_add_right, dotVector_add_right, dotVector_comm v u]
  have twoMul : ∀ x : DomainReal, add x x = mul (selection.ofRat 2) x := fun x => by
    have eq2 : (2 : Rat) = 1 + 1 := by decide +kernel
    rw [eq2, ofRat_add, ofRat_one, add_mul, one_mul]
  rw [← add_assoc, add_assoc (FiniteVector.dotVector u u), twoMul]

/-- Squared Euclidean norm of a scaled vector: `‖c · v‖^2 = (c * c) * ‖v‖^2`. -/
theorem sqNorm_scale {dimension : Nat} (c : DomainReal) (v : FiniteVector.carrier dimension) :
    sqNorm (FiniteVector.scaleVector c v) = mul (mul c c) (sqNorm v) := by
  unfold sqNorm
  rw [dotVector_scale_left, dotVector_scale_right, mul_assoc]

/-- Hölder `(L∞, L1)` bound on dot products: if `∀ i, |a_i| ≤ β`, then
`|⟨a, v⟩| ≤ β * ‖v‖_1`. -/
@[trust_claim] theorem dotVector_abs_le_l1 : {dimension : Nat} →
    {beta : Rat} → (0 ≤ beta) →
    (a v : FiniteVector.carrier dimension) →
    (∀ i, le (abs (a i)) (selection.ofRat beta)) →
    le (abs (FiniteVector.dotVector a v)) (mul (selection.ofRat beta) (l1Norm v))
  | 0, _, _, _, _, _ => by
      show le (abs zero) (mul _ zero)
      rw [abs_zero, mul_zero]
      exact le_refl zero
  | _ + 1, beta, betaNonneg, a, v, bound => by
      show le (abs (add (FiniteVector.dotVector (fun i => a i.castSucc) (fun i => v i.castSucc))
            (mul (a (Fin.last _)) (v (Fin.last _)))))
        (mul (selection.ofRat beta) (add (l1Norm (fun i => v i.castSucc)) (abs (v (Fin.last _)))))
      have ih := dotVector_abs_le_l1 betaNonneg (fun i => a i.castSucc) (fun i => v i.castSucc)
        (fun i => bound i.castSucc)
      have lastBound : le (abs (mul (a (Fin.last _)) (v (Fin.last _))))
          (mul (selection.ofRat beta) (abs (v (Fin.last _)))) := by
        rw [abs_mul]
        exact mul_le_mul_nonnegative_right (bound (Fin.last _)) (abs_nonnegative _)
      rw [mul_add]
      exact le_trans (abs_add_le _ _) (add_le_add ih lastBound)

/-- `L2` squared norm bound from `L∞` coordinate bound: if `∀ i, |b_i| ≤ β` (`0 ≤ β`),
then `‖b‖_2^2 ≤ d * β^2`. -/
@[trust_claim] theorem sqNorm_le_dim_mul_sq : {dimension : Nat} →
    {beta : Rat} → (0 ≤ beta) →
    (b : FiniteVector.carrier dimension) →
    (∀ i, le (abs (b i)) (selection.ofRat beta)) →
    le (sqNorm b) (selection.ofRat ((dimension : Rat) * (beta * beta)))
  | 0, beta, _, _, _ => by
      show le zero (selection.ofRat ((0 : Nat) * (beta * beta)))
      rw [show ((0 : Nat) : Rat) = 0 by decide, Rat.zero_mul, ofRat_zero]
      exact le_refl zero
  | n + 1, beta, betaNonneg, b, bound => by
      show le (add (sqNorm (fun i => b i.castSucc)) (mul (b (Fin.last _)) (b (Fin.last _))))
        (selection.ofRat (((n + 1 : Nat) : Rat) * (beta * beta)))
      have ih := sqNorm_le_dim_mul_sq betaNonneg (fun i => b i.castSucc) (fun i => bound i.castSucc)
      have lastSq : le (mul (b (Fin.last _)) (b (Fin.last _)))
          (selection.ofRat (beta * beta)) := by
        have eqAbs : mul (b (Fin.last _)) (b (Fin.last _)) =
            mul (abs (b (Fin.last _))) (abs (b (Fin.last _))) := by
          rw [← abs_mul, abs_of_nonnegative (mul_self_nonneg _)]
        rw [eqAbs, ofRat_mul]
        have s1 := mul_le_mul_nonnegative_left (bound (Fin.last _)) (abs_nonnegative (b (Fin.last _)))
        have s2 := mul_le_mul_nonnegative_right (bound (Fin.last _))
          (by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr betaNonneg)
        exact le_trans s1 s2
      have sumEq : (((n + 1 : Nat) : Rat) * (beta * beta)) =
          (n : Rat) * (beta * beta) + beta * beta := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide, Rat.add_mul, Rat.one_mul]
      rw [sumEq, ofRat_add]
      exact add_le_add ih lastSq

/-- Certified integral of a dot product with a fixed vector `v` equals the dot
product of the coordinate means with `v`. -/
theorem hasRealIntegral_dotVector {Ω : Type} {source : Space Ω}
    {measure : Measure source} (prob : Measure.IsProbability measure) :
    {dimension : Nat} →
    (v : FiniteVector.carrier dimension) →
    (g : Ω → FiniteVector.carrier dimension) →
    (m : FiniteVector.carrier dimension) →
    (∀ i, HasRealIntegral measure (fun ω => g ω i) (m i)) →
    HasRealIntegral measure (fun ω => FiniteVector.dotVector v (g ω))
      (FiniteVector.dotVector v m)
  | 0, _, _, _, _ => HasRealIntegral.const prob zero
  | _ + 1, v, g, m, coordInt => by
      have ih := hasRealIntegral_dotVector prob (fun i => v i.castSucc)
        (fun ω i => g ω i.castSucc) (fun i => m i.castSucc) (fun i => coordInt i.castSucc)
      exact ih.add ((coordInt (Fin.last _)).smul (v (Fin.last _)))

/-! ### Compiled `β`-Biased Gradient Specifications -/

/-- Compiled `β`-biased gradient along every directional line: there exists a
true covector `trueGrad` realizing all directional derivatives of `expectation`
at `point` such that `compiledMean` matches `trueGrad` within `β` in every
coordinate, within `β * ‖flatten v‖_1` along every direction `v`, and within
`d * β^2` in squared Euclidean norm. -/
def CompiledLineBiasedGradient {ty : Ty} (euclidean : Euclidean ty)
    (point : ty.denote base) (expectation : ty.denote base → DomainReal)
    (compiledMean : FiniteVector.carrier euclidean.dimension) (beta : Rat) : Prop :=
  0 ≤ beta ∧
    ∃ trueGrad : Interface.Cotangent ty point,
      (∀ direction : ty.denote base,
        HasDirectionalDerivative expectation (euclidean.line point direction)
          (Interface.pairing trueGrad (euclidean.toFiber point direction))) ∧
      (∀ coordinate : Fin euclidean.dimension,
        RealClose beta (compiledMean coordinate) (euclidean.chart point trueGrad coordinate)) ∧
      (∀ direction : ty.denote base,
        le (abs (sub (FiniteVector.dotVector compiledMean (euclidean.flatten direction))
              (Interface.pairing trueGrad (euclidean.toFiber point direction))))
          (mul (selection.ofRat beta) (l1Norm (euclidean.flatten direction)))) ∧
      le (sqNorm (FiniteVector.subVector compiledMean (euclidean.chart point trueGrad)))
        (selection.ofRat ((euclidean.dimension : Rat) * (beta * beta)))

/-- Compiled `β`-biased gradient against the full Fréchet derivative
`derivative` of `expectation` at `euclidean.flatten point`. -/
def CompiledBiasedGradient {ty : Ty} (euclidean : Euclidean ty)
    (point : ty.denote base)
    (derivative : FiniteVector.BoundedLinear euclidean.dimension 1)
    (compiledMean : FiniteVector.carrier euclidean.dimension) (beta : Rat) : Prop :=
  0 ≤ beta ∧
    ∃ trueGrad : Interface.Cotangent ty point,
      (∀ direction : ty.denote base,
        Interface.pairing trueGrad (euclidean.toFiber point direction) =
          derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩) ∧
      (∀ coordinate : Fin euclidean.dimension,
        RealClose beta (compiledMean coordinate) (euclidean.chart point trueGrad coordinate)) ∧
      (∀ direction : ty.denote base,
        le (abs (sub (FiniteVector.dotVector compiledMean (euclidean.flatten direction))
              (derivative.map (euclidean.flatten direction) ⟨0, Nat.zero_lt_one⟩)))
          (mul (selection.ofRat beta) (l1Norm (euclidean.flatten direction)))) ∧
      le (sqNorm (FiniteVector.subVector compiledMean (euclidean.chart point trueGrad)))
        (selection.ofRat ((euclidean.dimension : Rat) * (beta * beta)))

/-- Coordinate-level `(ε_g, M_g, δ)`-coupling between an ideal covector sample
`ideal : Ω → (Interface.covectorResult ty).denote base` and a compiled covector
coordinate readout `compiledCoord : Fin euclidean.dimension → Ω → DomainReal`. -/
def CovectorCoordCoupled {ty : Ty} (euclidean : Euclidean ty)
    {Ω : Type} {source : Space Ω} (point : ty.denote base)
    (epsG tailBound delta : Rat) (measure : Measure source)
    (ideal : Ω → (Interface.covectorResult ty).denote base)
    (compiledCoord : Fin euclidean.dimension → Ω → DomainReal) : Prop :=
  0 ≤ epsG ∧ 0 ≤ tailBound ∧ 0 ≤ delta ∧
    ∃ bad : Set Ω,
      source.Measurable bad ∧
        ENNReal.le (measure bad) (ENNReal.ofReal (selection.ofRat delta)) ∧
        (∀ ω, ¬ bad ω → ∀ coordinate : Fin euclidean.dimension,
          RealClose epsG (compiledCoord coordinate ω)
            (euclidean.chart point (delivered euclidean point (ideal ω)) coordinate)) ∧
        (∀ ω, bad ω → ∀ coordinate : Fin euclidean.dimension,
          le (abs (sub (compiledCoord coordinate ω)
                (euclidean.chart point (delivered euclidean point (ideal ω)) coordinate)))
            (selection.ofRat tailBound))

/-- Bridge from `ApproxCoupled` on a scalar real parameter's covector result
`Ty.product (Ty.real .all) (Ty.real .all)` to `CovectorCoordCoupled`. -/
@[trust_claim] theorem covectorCoordCoupled_of_approxCoupled_real
    {profile : Identity.ProfileKey} {Ω : Type} {source : Space Ω}
    (point : (Ty.real .all).denote base)
    {epsPrimal epsG boundG delta : Rat}
    (epsGNonneg : 0 ≤ epsG) (boundGNonneg : 0 ≤ boundG)
    {measure : Measure source}
    {ideal : Ω → (Interface.covectorResult (.real .all)).denote base}
    {observed : Ω → Outcome (ProfileSemantics.ProfileValue profile (Interface.covectorResult (.real .all)))}
    {compiledCoord : Fin Euclidean.real.dimension → Ω → DomainReal}
    (coupled : ApproxCoupled profile
      (.bounded (.product (.real .all epsPrimal) (.real .all epsG))) delta measure ideal observed)
    (readoutOnHeld : ∀ ω pWord gWord qG,
      observed ω = .held (pWord, gWord) → gWord.meaning = .finite qG →
      ∀ c : Fin Euclidean.real.dimension, compiledCoord c ω = selection.ofRat qG)
    (compiledBounded : ∀ ω c, le (abs (compiledCoord c ω)) (selection.ofRat boundG))
    (idealBounded : ∀ ω c,
      le (abs (Euclidean.real.chart point (delivered Euclidean.real point (ideal ω)) c))
        (selection.ofRat boundG)) :
    CovectorCoordCoupled Euclidean.real point epsG (2 * boundG) delta measure ideal compiledCoord := by
  obtain ⟨hd, bad, badMeas, badMass, good⟩ := coupled
  refine ⟨epsGNonneg, Rat.mul_nonneg (by decide) boundGNonneg, hd, bad, badMeas, badMass,
    fun ω notBad c => ?_, fun ω _ c => ?_⟩
  · obtain ⟨⟨pWord, gWord⟩, eqHeld, rel⟩ := good ω notBad
    generalize hIdeal : ideal ω = idVal at rel ⊢
    rcases idVal with ⟨pIdeal, gIdeal⟩
    cases rel with
    | product _ relG =>
        cases relG with
        | real repG _ closeG =>
            rw [readoutOnHeld ω pWord gWord _ eqHeld repG c]
            exact closeG
  · have tri := abs_add_le (compiledCoord c ω)
      (neg (Euclidean.real.chart point (delivered Euclidean.real point (ideal ω)) c))
    rw [← sub_eq_add_neg, abs_neg] at tri
    have twoEq : selection.ofRat (2 * boundG) = add (selection.ofRat boundG) (selection.ofRat boundG) := by
      rw [← ofRat_add]; congr 1; grind
    rw [twoEq]
    exact le_trans tri (add_le_add (compiledBounded ω c) (idealBounded ω c))

/-- Pull back a certified integral along a pushforward equality
`measure.map ideal idealMeas = law`. -/
private theorem hasRealIntegral_of_map_eq {Ω X : Type} {source : Space Ω} {target : Space X}
    {measure : Measure source} {law : Measure target}
    {ideal : Ω → X} (idealMeas : MeasurableMap source target ideal)
    (pushEq : measure.map ideal idealMeas = law)
    {f : X → DomainReal} {value : DomainReal}
    (intLaw : HasRealIntegral law f value) :
    HasRealIntegral measure (fun ω => f (ideal ω)) value := by
  rw [← pushEq] at intLaw
  obtain ⟨parts, hVal⟩ := intLaw
  exact ⟨parts.comap idealMeas, hVal⟩

/-! ### Orthogonal `UnbiasedGradientAnswer -> CompiledBiasedGradient` Bridges -/

/-- Orthogonal triangle-inequality bridge from `LineUnbiasedGradientAnswer`:
if `answer` certifies that `answer.exhibit` is an unbiased reverse-mode gradient
program for `program` at `point` over ideal `ℝ`, AND its compiled execution on
`(Ω, source, measure)` realizes `reverse.kernel (point.val, ())` with
`CovectorCoordCoupled ... epsG tailBound delta`, then the compiled estimator's
expectation satisfies `CompiledLineBiasedGradient` with bias
`β = epsG + tailBound * delta`. -/
@[trust_claim] theorem lineUnbiased_to_compiledBiasedGradient
    {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (answer : LineUnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : ty.denote base → DomainReal)
    (agreement : ∀ p : { p // valid p },
      HasRealIntegral (interpretation.kernel (p.val, ())) (fun sample => sample.val)
        (expectation p.val))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { p // valid p })
    {Ω : Type} {source : Space Ω} {measure : Measure source}
    (prob : Measure.IsProbability measure)
    {ideal : Ω → (Interface.covectorResult ty).denote base}
    (idealMeas : MeasurableMap source (Interface.covectorResult_firstOrder ty).space ideal)
    (lawEq : measure.map ideal idealMeas = reverse.kernel (point.val, ()))
    {compiledCoord : Fin euclidean.dimension → Ω → DomainReal}
    {compiledMean : FiniteVector.carrier euclidean.dimension}
    {epsG tailBound delta : Rat}
    (coupled : CovectorCoordCoupled euclidean point.val epsG tailBound delta measure ideal compiledCoord)
    (compiledInt : ∀ coordinate : Fin euclidean.dimension,
      HasRealIntegral measure (compiledCoord coordinate) (compiledMean coordinate)) :
    CompiledLineBiasedGradient euclidean point.val expectation compiledMean
      (epsG + tailBound * delta) := by
  obtain ⟨_, trueGrad, idealCoords, pairs⟩ :=
    answer.correct interpretation expectation agreement reverse point
  obtain ⟨epsN, tailN, deltaN, bad, badMeas, badMass, goodDiff, badDiff⟩ := coupled
  have betaNonneg : 0 ≤ epsG + tailBound * delta :=
    Rat.add_nonneg epsN (Rat.mul_nonneg tailN deltaN)
  have coordBias : ∀ coordinate : Fin euclidean.dimension,
      RealClose (epsG + tailBound * delta)
        (compiledMean coordinate) (euclidean.chart point.val trueGrad coordinate) := by
    intro coordinate
    have idealInt := hasRealIntegral_of_map_eq idealMeas lawEq (idealCoords coordinate)
    exact expectation_drift_tail_bound prob epsN tailN deltaN badMeas badMass
      (fun ω notBad => (goodDiff ω notBad coordinate).2)
      (fun ω isBad => badDiff ω isBad coordinate)
      (compiledInt coordinate) idealInt
  refine ⟨betaNonneg, trueGrad, pairs, coordBias, fun direction => ?_, ?_⟩
  · rw [euclidean.pairing_chart point.val trueGrad, euclidean.chart_toFiber,
      ← dotVector_sub_left]
    exact dotVector_abs_le_l1 betaNonneg
      (FiniteVector.subVector compiledMean (euclidean.chart point.val trueGrad))
      (euclidean.flatten direction)
      (fun i => (coordBias i).2)
  · exact sqNorm_le_dim_mul_sq betaNonneg
      (FiniteVector.subVector compiledMean (euclidean.chart point.val trueGrad))
      (fun i => (coordBias i).2)

/-- Orthogonal triangle-inequality bridge from full `UnbiasedGradientAnswer`
against `FiniteVector.HasFrechetDerivative`: every compiled coordinate mean
matches the true Fréchet gradient within `β = epsG + tailBound * delta`. -/
@[trust_claim] theorem unbiased_to_compiledBiasedGradient
    {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (answer : UnbiasedGradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : FiniteVector.carrier euclidean.dimension → DomainReal)
    (agreement : ∀ p : { p // valid p },
      HasRealIntegral (interpretation.kernel (p.val, ())) (fun sample => sample.val)
        (expectation (euclidean.flatten p.val)))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { p // valid p })
    {derivative : FiniteVector.BoundedLinear euclidean.dimension 1}
    (differentiable : FiniteVector.HasFrechetDerivative
      (fun coordinates _ => expectation coordinates) (euclidean.flatten point.val) derivative)
    {Ω : Type} {source : Space Ω} {measure : Measure source}
    (prob : Measure.IsProbability measure)
    {ideal : Ω → (Interface.covectorResult ty).denote base}
    (idealMeas : MeasurableMap source (Interface.covectorResult_firstOrder ty).space ideal)
    (lawEq : measure.map ideal idealMeas = reverse.kernel (point.val, ()))
    {compiledCoord : Fin euclidean.dimension → Ω → DomainReal}
    {compiledMean : FiniteVector.carrier euclidean.dimension}
    {epsG tailBound delta : Rat}
    (coupled : CovectorCoordCoupled euclidean point.val epsG tailBound delta measure ideal compiledCoord)
    (compiledInt : ∀ coordinate : Fin euclidean.dimension,
      HasRealIntegral measure (compiledCoord coordinate) (compiledMean coordinate)) :
    CompiledBiasedGradient euclidean point.val derivative compiledMean
      (epsG + tailBound * delta) := by
  obtain ⟨trueGrad, idealCoords, pairs⟩ :=
    answer.correct interpretation expectation agreement reverse point differentiable
  obtain ⟨epsN, tailN, deltaN, bad, badMeas, badMass, goodDiff, badDiff⟩ := coupled
  have betaNonneg : 0 ≤ epsG + tailBound * delta :=
    Rat.add_nonneg epsN (Rat.mul_nonneg tailN deltaN)
  have coordBias : ∀ coordinate : Fin euclidean.dimension,
      RealClose (epsG + tailBound * delta)
        (compiledMean coordinate) (euclidean.chart point.val trueGrad coordinate) := by
    intro coordinate
    have idealInt := hasRealIntegral_of_map_eq idealMeas lawEq (idealCoords coordinate)
    exact expectation_drift_tail_bound prob epsN tailN deltaN badMeas badMass
      (fun ω notBad => (goodDiff ω notBad coordinate).2)
      (fun ω isBad => badDiff ω isBad coordinate)
      (compiledInt coordinate) idealInt
  refine ⟨betaNonneg, trueGrad, pairs, coordBias, fun direction => ?_, ?_⟩
  · rw [← pairs direction, euclidean.pairing_chart point.val trueGrad, euclidean.chart_toFiber,
      ← dotVector_sub_left]
    exact dotVector_abs_le_l1 betaNonneg
      (FiniteVector.subVector compiledMean (euclidean.chart point.val trueGrad))
      (euclidean.flatten direction)
      (fun i => (coordBias i).2)
  · exact sqNorm_le_dim_mul_sq betaNonneg
      (FiniteVector.subVector compiledMean (euclidean.chart point.val trueGrad))
      (fun i => (coordBias i).2)

/-- Specialization of `unbiased_to_compiledBiasedGradient` to an exact
`GradientAnswer` via `Request.unbiasedOfExact`. -/
@[trust_claim] theorem exact_to_compiledBiasedGradient
    {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
    {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (answer : GradientAnswer euclidean valid program)
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    (expectation : FiniteVector.carrier euclidean.dimension → DomainReal)
    (agreement : ∀ p : { p // valid p },
      HasRealIntegral (interpretation.kernel (p.val, ())) (fun sample => sample.val)
        (expectation (euclidean.flatten p.val)))
    (reverse : FirstOrderInterpretation euclidean.parameter_context
      (Interface.covectorResult_firstOrder ty) answer.exhibit)
    (point : { p // valid p })
    {derivative : FiniteVector.BoundedLinear euclidean.dimension 1}
    (differentiable : FiniteVector.HasFrechetDerivative
      (fun coordinates _ => expectation coordinates) (euclidean.flatten point.val) derivative)
    {Ω : Type} {source : Space Ω} {measure : Measure source}
    (prob : Measure.IsProbability measure)
    {ideal : Ω → (Interface.covectorResult ty).denote base}
    (idealMeas : MeasurableMap source (Interface.covectorResult_firstOrder ty).space ideal)
    (lawEq : measure.map ideal idealMeas = reverse.kernel (point.val, ()))
    {compiledCoord : Fin euclidean.dimension → Ω → DomainReal}
    {compiledMean : FiniteVector.carrier euclidean.dimension}
    {epsG tailBound delta : Rat}
    (coupled : CovectorCoordCoupled euclidean point.val epsG tailBound delta measure ideal compiledCoord)
    (compiledInt : ∀ coordinate : Fin euclidean.dimension,
      HasRealIntegral measure (compiledCoord coordinate) (compiledMean coordinate)) :
    CompiledBiasedGradient euclidean point.val derivative compiledMean
      (epsG + tailBound * delta) :=
  unbiased_to_compiledBiasedGradient (Request.unbiasedOfExact answer) interpretation expectation
    agreement reverse point differentiable prob idealMeas lawEq coupled compiledInt

/-! ### Biased-SGD Stationary-Neighborhood Corollary -/

/-- `L`-smoothness descent inequality at a single point `θ` with gradient `g`. -/
def SmoothAt {dimension : Nat} (f : FiniteVector.carrier dimension → DomainReal)
    (theta g : FiniteVector.carrier dimension) (smoothL : DomainReal) : Prop :=
  ∀ next : FiniteVector.carrier dimension,
    le (f next)
      (add (add (f theta) (FiniteVector.dotVector g (FiniteVector.subVector next theta)))
        (mul (div smoothL (selection.ofRat 2)) (sqNorm (FiniteVector.subVector next theta))))

/-- Single-step biased-SGD descent lemma: under `L`-smoothness at `θ` with step
size `0 < η ≤ 1 / L`, compiled mean `m` satisfying `‖m - g‖_2^2 ≤ β_sq`, and
zero-mean noise variance `E[‖gHat - m‖_2^2] ≤ σ_sq`,
`(η / 2) ‖g‖_2^2 ≤ f(θ) - E[f(θ - η gHat)] + (η / 2) β_sq + (L η^2 / 2) σ_sq`. -/
@[trust_claim] theorem biased_sgd_step_descent {dimension : Nat} {Ω : Type} {source : Space Ω}
    {measure : Measure source} (prob : Measure.IsProbability measure)
    {f : FiniteVector.carrier dimension → DomainReal}
    {theta g m : FiniteVector.carrier dimension}
    {smoothL eta betaSq sigmaSq nextExp noiseVar : DomainReal}
    {gHat : Ω → FiniteVector.carrier dimension}
    (smoothLPos : lt zero smoothL)
    (etaPos : lt zero eta)
    (stepBound : le (mul smoothL eta) one)
    (smooth : SmoothAt f theta g smoothL)
    (biasBound : le (sqNorm (FiniteVector.subVector m g)) betaSq)
    (coordMean : ∀ i, HasRealIntegral measure (fun ω => gHat ω i) (m i))
    (noiseInt : HasRealIntegral measure (fun ω => sqNorm (FiniteVector.subVector (gHat ω) m)) noiseVar)
    (varBound : le noiseVar sigmaSq)
    (nextInt : HasRealIntegral measure
      (fun ω => f (FiniteVector.subVector theta (FiniteVector.scaleVector eta (gHat ω)))) nextExp) :
    le (mul (div eta (selection.ofRat 2)) (sqNorm g))
      (add (add (sub (f theta) nextExp)
            (mul (div eta (selection.ofRat 2)) betaSq))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq)) := by
  have twoPos : lt zero (selection.ofRat 2) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 2).mpr (by decide)
  have halfPos : lt zero (div eta (selection.ofRat 2)) := div_positive etaPos twoPos
  have lHalfNonneg : le zero (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) :=
    le_of_lt (div_positive (mul_positive smoothLPos (mul_positive etaPos etaPos)) twoPos)
  have subVecEq : ∀ ω,
      FiniteVector.subVector (FiniteVector.subVector theta (FiniteVector.scaleVector eta (gHat ω))) theta =
        FiniteVector.scaleVector (neg eta) (gHat ω) := fun ω =>
    funext fun i => by
      show sub (sub (theta i) (mul eta (gHat ω i))) (theta i) = mul (neg eta) (gHat ω i)
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (theta i), add_assoc, add_neg, add_zero,
        neg_mul]
  have decompG : ∀ ω, gHat ω = FiniteVector.addVector m (FiniteVector.subVector (gHat ω) m) := fun ω =>
    funext fun i => by
      show gHat ω i = add (m i) (sub (gHat ω i) (m i))
      rw [add_comm, sub_add_cancel]
  have sqGInt : HasRealIntegral measure (fun ω => sqNorm (gHat ω)) (add (sqNorm m) noiseVar) := by
    have crossInt : HasRealIntegral measure
        (fun ω => FiniteVector.dotVector m (FiniteVector.subVector (gHat ω) m)) zero := by
      have zeroCoord : ∀ i, HasRealIntegral measure (fun ω => sub (gHat ω i) (m i)) zero := fun i => by
        have h := (coordMean i).sub (HasRealIntegral.const prob (m i))
        rwa [sub_self] at h
      have h := hasRealIntegral_dotVector prob m (fun ω => FiniteVector.subVector (gHat ω) m)
        (FiniteVector.zeroVector dimension) zeroCoord
      rwa [FiniteVector.dotVector_zeroVector] at h
    have comb := ((HasRealIntegral.const prob (sqNorm m)).add
      (crossInt.smul (selection.ofRat 2))).add noiseInt
    rw [mul_zero, add_zero] at comb
    exact comb.congr fun ω => by
      have h := sqNorm_add_expand m (FiniteVector.subVector (gHat ω) m)
      rw [← decompG ω] at h
      exact h.symm
  have linInt : HasRealIntegral measure
      (fun ω => FiniteVector.dotVector g (FiniteVector.scaleVector (neg eta) (gHat ω)))
      (mul (neg eta) (FiniteVector.dotVector g m)) := by
    have h := (hasRealIntegral_dotVector prob g gHat m coordMean).smul (neg eta)
    exact h.congr fun ω => (dotVector_scale_right (neg eta) g (gHat ω)).symm
  have quadInt : HasRealIntegral measure
      (fun ω => mul (div smoothL (selection.ofRat 2))
        (sqNorm (FiniteVector.scaleVector (neg eta) (gHat ω))))
      (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) (add (sqNorm m) noiseVar)) := by
    have h := sqGInt.smul (div (mul smoothL (mul eta eta)) (selection.ofRat 2))
    exact h.congr fun ω => by
      rw [sqNorm_scale, neg_mul, mul_neg, neg_neg, div_eq_mul_inverse, div_eq_mul_inverse]
      calc
        mul (mul (mul smoothL (mul eta eta)) (inverse (selection.ofRat 2))) (sqNorm (gHat ω))
          = mul (mul smoothL (mul (mul eta eta) (inverse (selection.ofRat 2)))) (sqNorm (gHat ω)) := by
              rw [mul_assoc smoothL]
        _ = mul (mul smoothL (mul (inverse (selection.ofRat 2)) (mul eta eta))) (sqNorm (gHat ω)) := by
              rw [mul_comm (mul eta eta)]
        _ = mul (mul (mul smoothL (inverse (selection.ofRat 2))) (mul eta eta)) (sqNorm (gHat ω)) := by
              rw [← mul_assoc smoothL]
        _ = mul (mul smoothL (inverse (selection.ofRat 2))) (mul (mul eta eta) (sqNorm (gHat ω))) := by
              rw [mul_assoc]
  have rhsInt := ((HasRealIntegral.const prob (f theta)).add linInt).add quadInt
  have diffNonneg := (rhsInt.sub nextInt).value_nonnegative fun ω => by
    have sm := smooth (FiniteVector.subVector theta (FiniteVector.scaleVector eta (gHat ω)))
    rw [subVecEq ω] at sm
    have s := add_le_add sm (le_refl (neg (f (FiniteVector.subVector theta (FiniteVector.scaleVector eta (gHat ω))))))
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at s
  have nextLe : le nextExp
      (add (add (f theta) (mul (neg eta) (FiniteVector.dotVector g m)))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) (add (sqNorm m) noiseVar))) := by
    have s := add_le_add diffNonneg (le_refl nextExp)
    rwa [zero_add, sub_add_cancel] at s
  have lEtaSqLeHalf : le (div (mul smoothL (mul eta eta)) (selection.ofRat 2))
      (div eta (selection.ofRat 2)) := by
    have h := mul_le_mul_nonnegative_right stepBound (le_of_lt etaPos)
    rw [one_mul, mul_assoc] at h
    exact div_le_div_right twoPos h
  have stepM : le (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) (sqNorm m))
      (mul (div eta (selection.ofRat 2)) (sqNorm m)) :=
    mul_le_mul_nonnegative_right lEtaSqLeHalf (sqNorm_nonneg m)
  have stepVar : le (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) noiseVar)
      (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq) :=
    mul_le_mul_nonnegative_left varBound lHalfNonneg
  have identity :
      add (mul (neg eta) (FiniteVector.dotVector g m))
        (mul (div eta (selection.ofRat 2)) (sqNorm m)) =
      add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
        (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g))) := by
    have mEq : m = FiniteVector.addVector g (FiniteVector.subVector m g) :=
      funext fun i => by show m i = add (g i) (sub (m i) (g i)); rw [add_comm, sub_add_cancel]
    have sqExp := sqNorm_add_expand g (FiniteVector.subVector m g)
    rw [← mEq] at sqExp
    have dotExp : FiniteVector.dotVector g m =
        add (sqNorm g) (FiniteVector.dotVector g (FiniteVector.subVector m g)) := by
      conv => lhs; rw [mEq]
      rw [dotVector_add_right]
      rfl
    rw [sqExp, dotExp]
    have twoCancel : ∀ x : DomainReal,
        mul (div eta (selection.ofRat 2)) (mul (selection.ofRat 2) x) = mul eta x := fun x => by
      rw [div_eq_mul_inverse, ← mul_assoc, mul_assoc eta, mul_comm (inverse (selection.ofRat 2)),
        mul_inverse_cancel_of_positive twoPos, mul_one]
    have halfAdd : mul (div eta (selection.ofRat 2)) (sqNorm g) =
        sub (mul eta (sqNorm g)) (mul (div eta (selection.ofRat 2)) (sqNorm g)) := by
      have eqTwo : mul (selection.ofRat 2) (div eta (selection.ofRat 2)) = eta := by
        rw [div_eq_mul_inverse, mul_comm eta, ← mul_assoc, mul_inverse_cancel_of_positive twoPos,
          one_mul]
      have double : add (mul (div eta (selection.ofRat 2)) (sqNorm g))
          (mul (div eta (selection.ofRat 2)) (sqNorm g)) = mul eta (sqNorm g) := by
        have e2 : (2 : Rat) = 1 + 1 := by decide +kernel
        have s : add (div eta (selection.ofRat 2)) (div eta (selection.ofRat 2)) = eta := by
          calc
            add (div eta (selection.ofRat 2)) (div eta (selection.ofRat 2))
              = mul (add one one) (div eta (selection.ofRat 2)) := by rw [add_mul, one_mul]
            _ = mul (selection.ofRat 2) (div eta (selection.ofRat 2)) := by
                  rw [e2, ofRat_add, ofRat_one]
            _ = eta := eqTwo
        rw [← add_mul, s]
      rw [← double, sub_eq_add_neg, add_assoc, add_neg, add_zero]
    rw [mul_add, mul_add, mul_add, twoCancel, neg_mul, neg_mul]
    have lhsRewrite : add
        (add (neg (mul eta (sqNorm g))) (neg (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g)))))
        (add (add (mul (div eta (selection.ofRat 2)) (sqNorm g))
            (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g))))
          (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g)))) =
        add (add (neg (mul eta (sqNorm g))) (mul (div eta (selection.ofRat 2)) (sqNorm g)))
          (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g))) := by
      have c1 : add (neg (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g))))
          (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g))) = zero := by
        rw [add_comm, add_neg]
      calc
        add
            (add (neg (mul eta (sqNorm g))) (neg (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g)))))
            (add (add (mul (div eta (selection.ofRat 2)) (sqNorm g))
                (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g))))
              (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g))))
          = add (add (add (neg (mul eta (sqNorm g))) (mul (div eta (selection.ofRat 2)) (sqNorm g)))
              (add (neg (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g))))
                (mul eta (FiniteVector.dotVector g (FiniteVector.subVector m g)))))
              (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g))) := by
            rw [← add_assoc, add_add_add_comm]
        _ = add (add (neg (mul eta (sqNorm g))) (mul (div eta (selection.ofRat 2)) (sqNorm g)))
              (mul (div eta (selection.ofRat 2)) (sqNorm (FiniteVector.subVector m g))) := by
            rw [c1, add_zero]
    rw [lhsRewrite]
    have negHalf : add (neg (mul eta (sqNorm g))) (mul (div eta (selection.ofRat 2)) (sqNorm g)) =
        neg (mul (div eta (selection.ofRat 2)) (sqNorm g)) := by
      conv => lhs; arg 2; rw [halfAdd]
      rw [sub_eq_add_neg, ← add_assoc, add_comm (neg (mul eta (sqNorm g))), add_neg, zero_add]
    rw [negHalf]
  have quadSplit : mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) (add (sqNorm m) noiseVar) =
      add (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) (sqNorm m))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) noiseVar) := mul_add _ _ _
  rw [quadSplit] at nextLe
  have step1 := le_trans nextLe (add_le_add (le_refl _) (add_le_add stepM stepVar))
  rw [← add_assoc, add_assoc (f theta), identity] at step1
  have biasScaled := mul_le_mul_nonnegative_left biasBound (le_of_lt halfPos)
  have step2 := le_trans step1 (add_le_add (add_le_add (le_refl _) (add_le_add (le_refl _) biasScaled)) (le_refl _))
  have rearranged := add_le_add step2 (le_refl (sub (mul (div eta (selection.ofRat 2)) (sqNorm g)) nextExp))
  have lhsEq : add nextExp (sub (mul (div eta (selection.ofRat 2)) (sqNorm g)) nextExp) =
      mul (div eta (selection.ofRat 2)) (sqNorm g) := by
    rw [add_comm, sub_add_cancel]
  have rhsEq : add
      (add (add (f theta) (add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
            (mul (div eta (selection.ofRat 2)) betaSq)))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))
      (sub (mul (div eta (selection.ofRat 2)) (sqNorm g)) nextExp) =
      add (add (sub (f theta) nextExp) (mul (div eta (selection.ofRat 2)) betaSq))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq) := by
    have cancelHalf : add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
        (mul (div eta (selection.ofRat 2)) (sqNorm g)) = zero := by
      rw [add_comm, add_neg]
    calc
      add
          (add (add (f theta) (add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
                (mul (div eta (selection.ofRat 2)) betaSq)))
            (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))
          (sub (mul (div eta (selection.ofRat 2)) (sqNorm g)) nextExp)
        = add (add (add (f theta) (neg nextExp))
              (add (add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
                    (mul (div eta (selection.ofRat 2)) (sqNorm g)))
                (mul (div eta (selection.ofRat 2)) betaSq)))
            (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq) := by
          rw [sub_eq_add_neg]
          simp only [add_assoc]
          have p1 : add (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq)
              (add (mul (div eta (selection.ofRat 2)) (sqNorm g)) (neg nextExp)) =
              add (mul (div eta (selection.ofRat 2)) (sqNorm g))
                (add (neg nextExp) (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq)) := by
            rw [add_comm (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq),
              add_assoc, add_comm (neg nextExp)]
          rw [p1]
          have p2 : add (mul (div eta (selection.ofRat 2)) betaSq)
              (add (mul (div eta (selection.ofRat 2)) (sqNorm g))
                (add (neg nextExp) (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))) =
              add (mul (div eta (selection.ofRat 2)) (sqNorm g))
                (add (neg nextExp)
                  (add (mul (div eta (selection.ofRat 2)) betaSq)
                    (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))) := by
            rw [← add_assoc, add_comm (mul (div eta (selection.ofRat 2)) betaSq), add_assoc,
              ← add_assoc (mul (div eta (selection.ofRat 2)) betaSq),
              add_comm (mul (div eta (selection.ofRat 2)) betaSq) (neg nextExp), add_assoc]
          rw [p2]
          have p3 : add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
              (add (mul (div eta (selection.ofRat 2)) (sqNorm g))
                (add (neg nextExp)
                  (add (mul (div eta (selection.ofRat 2)) betaSq)
                    (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq)))) =
              add (neg nextExp)
                (add (add (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))
                      (mul (div eta (selection.ofRat 2)) (sqNorm g)))
                  (add (mul (div eta (selection.ofRat 2)) betaSq)
                    (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))) := by
            rw [← add_assoc, ← add_assoc, add_comm (add (neg _) _) (neg nextExp), add_assoc]
          rw [p3, add_assoc (neg (mul (div eta (selection.ofRat 2)) (sqNorm g)))]
      _ = add (add (sub (f theta) nextExp) (mul (div eta (selection.ofRat 2)) betaSq))
            (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq) := by
          rw [cancelHalf, zero_add, ← sub_eq_add_neg]
  rwa [lhsEq, rhsEq] at rearranged

/-- Finite prefix sum `∑_{t < steps} a(t)` over `Dedekind`. -/
def prefixSum (a : Nat → DomainReal) : Nat → DomainReal
  | 0 => zero
  | n + 1 => add (prefixSum a n) (a n)

private theorem prefixSum_telescope (fVal : Nat → DomainReal) :
    ∀ steps : Nat,
      prefixSum (fun t => sub (fVal t) (fVal (t + 1))) steps = sub (fVal 0) (fVal steps)
  | 0 => (sub_self (fVal 0)).symm
  | n + 1 => by
      simp only [prefixSum, prefixSum_telescope fVal n]
      exact sub_add_sub (fVal 0) (fVal n) (fVal (n + 1))

private theorem prefixSum_const (c : DomainReal) :
    ∀ steps : Nat, prefixSum (fun _ => c) steps = mul (selection.ofRat (steps : Rat)) c
  | 0 => by simp only [prefixSum, show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero, zero_mul]
  | n + 1 => by
      simp only [prefixSum, prefixSum_const c n, Rat.natCast_add,
        show ((1 : Nat) : Rat) = 1 by decide, ofRat_add, ofRat_one, add_mul, one_mul]

private theorem prefixSum_add (a b : Nat → DomainReal) :
    ∀ steps : Nat, prefixSum (fun t => add (a t) (b t)) steps =
      add (prefixSum a steps) (prefixSum b steps)
  | 0 => (add_zero zero).symm
  | n + 1 => by
      simp only [prefixSum, prefixSum_add a b n]
      exact add_add_add_comm _ _ _ _

private theorem prefixSum_smul (c : DomainReal) (a : Nat → DomainReal) :
    ∀ steps : Nat, prefixSum (fun t => mul c (a t)) steps = mul c (prefixSum a steps)
  | 0 => (mul_zero c).symm
  | n + 1 => by
      simp only [prefixSum, prefixSum_smul c a n, mul_add]

private theorem prefixSum_le {a b : Nat → DomainReal} :
    ∀ steps : Nat, (∀ t, t < steps → le (a t) (b t)) → le (prefixSum a steps) (prefixSum b steps)
  | 0, _ => le_refl zero
  | n + 1, h =>
      add_le_add (prefixSum_le n (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h n (Nat.lt_succ_self n))

/-- Biased-SGD stationary-neighborhood corollary (Ajalloeian & Stich 2020):
if expected objective values `fExp t` and expected squared gradient norms
`gradSqExp t` satisfy the per-step descent inequality with bias `β_sq` and
noise variance `σ_sq` over `steps > 0` iterations, and `fExp steps ≥ fStar`, then
`(1 / T) ∑_{t<T} E[‖∇f(θ_t)‖_2^2] ≤ 2 (fExp 0 - fStar) / (η T) + β_sq + L η σ_sq`. -/
@[trust_claim] theorem biased_sgd_stationary_neighborhood
    {steps : Nat} (stepsPos : 0 < steps)
    {smoothL eta betaSq sigmaSq fStar : DomainReal}
    (etaPos : lt zero eta)
    {fExp gradSqExp : Nat → DomainReal}
    (lowerBound : le fStar (fExp steps))
    (stepDescent : ∀ t, t < steps →
      le (mul (div eta (selection.ofRat 2)) (gradSqExp t))
        (add (add (sub (fExp t) (fExp (t + 1)))
              (mul (div eta (selection.ofRat 2)) betaSq))
          (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))) :
    le (div (prefixSum gradSqExp steps) (selection.ofRat (steps : Rat)))
      (add (add (div (mul (selection.ofRat 2) (sub (fExp 0) fStar))
              (mul eta (selection.ofRat (steps : Rat))))
            betaSq)
        (mul (mul smoothL eta) sigmaSq)) := by
  have twoPos : lt zero (selection.ofRat 2) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 2).mpr (by decide)
  have tPos : lt zero (selection.ofRat (steps : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 (steps : Rat)).mpr (by exact_mod_cast stepsPos)
  have halfEtaPos : lt zero (div eta (selection.ofRat 2)) := div_positive etaPos twoPos
  have denomPos : lt zero (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) :=
    mul_positive halfEtaPos tPos
  have summed := prefixSum_le steps stepDescent
  rw [prefixSum_smul, prefixSum_add, prefixSum_add, prefixSum_telescope, prefixSum_const,
    prefixSum_const] at summed
  have fGapLe : le (sub (fExp 0) (fExp steps)) (sub (fExp 0) fStar) :=
    add_le_add (le_refl (fExp 0)) (neg_le_neg_iff.mpr lowerBound)
  have summedBound := le_trans summed (add_le_add (add_le_add fGapLe (le_refl _)) (le_refl _))
  have divided := div_le_div_right denomPos summedBound
  have lhsEq : div (mul (div eta (selection.ofRat 2)) (prefixSum gradSqExp steps))
      (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) =
      div (prefixSum gradSqExp steps) (selection.ofRat (steps : Rat)) := by
    rw [div_eq_mul_inverse, inverse_mul (nonzero_of_positive halfEtaPos) (nonzero_of_positive tPos),
      mul_mul_mul_comm, mul_inverse_cancel_of_positive halfEtaPos, one_mul, ← div_eq_mul_inverse]
  have term1Eq : div (sub (fExp 0) fStar)
      (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) =
      div (mul (selection.ofRat 2) (sub (fExp 0) fStar))
        (mul eta (selection.ofRat (steps : Rat))) := by
    have etaTPos := mul_positive etaPos tPos
    have denomRewrite : mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat)) =
        div (mul eta (selection.ofRat (steps : Rat))) (selection.ofRat 2) := by
      rw [div_eq_mul_inverse, div_eq_mul_inverse, mul_assoc,
        mul_comm (inverse (selection.ofRat 2)), ← mul_assoc]
    rw [denomRewrite, div_eq_mul_inverse, div_eq_mul_inverse,
      inverse_mul (nonzero_of_positive etaTPos) (nonzero_of_positive (inverse_of_positive_positive twoPos)),
      inverse_inverse,
      mul_comm (inverse (mul eta (selection.ofRat (steps : Rat)))) (selection.ofRat 2),
      ← mul_assoc, mul_comm (sub (fExp 0) fStar) (selection.ofRat 2), ← div_eq_mul_inverse]
  have term2Eq : div (mul (selection.ofRat (steps : Rat)) (mul (div eta (selection.ofRat 2)) betaSq))
      (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) = betaSq := by
    have numEq : mul (selection.ofRat (steps : Rat)) (mul (div eta (selection.ofRat 2)) betaSq) =
        mul betaSq (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) := by
      rw [mul_comm (div eta (selection.ofRat 2)) betaSq, ← mul_assoc,
        mul_comm (selection.ofRat (steps : Rat)) betaSq, mul_assoc,
        mul_comm (selection.ofRat (steps : Rat)) (div eta (selection.ofRat 2))]
    rw [numEq, div_eq_mul_inverse, mul_assoc, mul_inverse_cancel_of_positive denomPos, mul_one]
  have term3Eq : div (mul (selection.ofRat (steps : Rat))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))
      (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))) =
      mul (mul smoothL eta) sigmaSq := by
    have numRewrite : mul (selection.ofRat (steps : Rat))
        (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq) =
        mul (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat)))
          (mul (mul smoothL eta) sigmaSq) := by
      have eqL : div (mul smoothL (mul eta eta)) (selection.ofRat 2) =
          mul (div eta (selection.ofRat 2)) (mul smoothL eta) := by
        rw [div_eq_mul_inverse, div_eq_mul_inverse]
        calc
          mul (mul smoothL (mul eta eta)) (inverse (selection.ofRat 2))
            = mul (mul (mul smoothL eta) eta) (inverse (selection.ofRat 2)) := by
              rw [← mul_assoc smoothL]
          _ = mul (mul eta (mul smoothL eta)) (inverse (selection.ofRat 2)) := by
              rw [mul_comm (mul smoothL eta) eta]
          _ = mul (mul eta (inverse (selection.ofRat 2))) (mul smoothL eta) := by
              rw [mul_assoc eta, mul_comm (mul smoothL eta), ← mul_assoc]
      rw [eqL, mul_assoc (div eta (selection.ofRat 2)),
        ← mul_assoc (selection.ofRat (steps : Rat)),
        mul_comm (selection.ofRat (steps : Rat)) (div eta (selection.ofRat 2))]
    rw [numRewrite, div_eq_mul_inverse, mul_comm (mul (div eta (selection.ofRat 2)) (selection.ofRat (steps : Rat))),
      mul_assoc, mul_inverse_cancel_of_positive denomPos, mul_one]
  rw [lhsEq, add_div, add_div, term1Eq, term2Eq, term3Eq] at divided
  exact divided

/-- End-to-end compiled biased-SGD corollary: plugs `β_sq = d * (ε_g + M_g * δ)^2`
directly from `CompiledBiasedGradient` into `biased_sgd_stationary_neighborhood`,
showing expected squared gradient norm enters `O(d * (ε_g + M_g * δ)^2)`. -/
@[trust_claim] theorem compiled_biased_sgd_neighborhood
    {dimension steps : Nat} (stepsPos : 0 < steps)
    {epsG tailBound delta : Rat}
    {smoothL eta sigmaSq fStar : DomainReal}
    (etaPos : lt zero eta)
    {fExp gradSqExp : Nat → DomainReal}
    (lowerBound : le fStar (fExp steps))
    (stepDescent : ∀ t, t < steps →
      le (mul (div eta (selection.ofRat 2)) (gradSqExp t))
        (add (add (sub (fExp t) (fExp (t + 1)))
              (mul (div eta (selection.ofRat 2))
                (selection.ofRat ((dimension : Rat) *
                  ((epsG + tailBound * delta) * (epsG + tailBound * delta))))))
          (mul (div (mul smoothL (mul eta eta)) (selection.ofRat 2)) sigmaSq))) :
    le (div (prefixSum gradSqExp steps) (selection.ofRat (steps : Rat)))
      (add (add (div (mul (selection.ofRat 2) (sub (fExp 0) fStar))
              (mul eta (selection.ofRat (steps : Rat))))
            (selection.ofRat ((dimension : Rat) *
              ((epsG + tailBound * delta) * (epsG + tailBound * delta)))))
        (mul (mul smoothL eta) sigmaSq)) :=
  biased_sgd_stationary_neighborhood stepsPos etaPos lowerBound stepDescent

end RePPL.Execution.Error.BiasedGradient
