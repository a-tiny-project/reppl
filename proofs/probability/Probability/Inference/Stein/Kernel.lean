module

public import Probability.Analysis.Gaussian.Dominator
public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Analysis.Sqrt
public import Probability.Inference.Stein.IntegrationByParts
public import Probability.Inference.Stein.UStatistic
import Probability.Inference.Stein.GaussianMoment
import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis
open Probability.Analysis.Gaussian
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous

public section

/-- A symmetric differentiable reproducing-style kernel on `ℝ^d` carrying its
first partial derivatives in both arguments and its mixed diagonal second
partials `∂²_{x_i y_i} k(x, y)`. -/
structure DiffKernel (d : Nat) where
  k : (Fin d → Carrier) → (Fin d → Carrier) → Carrier
  gradX : (Fin d → Carrier) → (Fin d → Carrier) → (Fin d → Carrier)
  gradY : (Fin d → Carrier) → (Fin d → Carrier) → (Fin d → Carrier)
  mixedDiag : (Fin d → Carrier) → (Fin d → Carrier) → (Fin d → Carrier)
  symm : ∀ x y, k x y = k y x
  gradX_spec : ∀ x y i, HasPartialDerivative (fun z => k z y) x i (gradX x y i)
  gradY_spec : ∀ x y i, HasPartialDerivative (fun z => k x z) y i (gradY x y i)
  mixedDiag_spec_x : ∀ x y i, HasPartialDerivative (fun z => gradY z y i) x i (mixedDiag x y i)
  mixedDiag_spec_y : ∀ x y i, HasPartialDerivative (fun z => gradX x z i) y i (mixedDiag x y i)

/-- Symmetry of `k` forces `∇_y k(x, y) = ∇_x k(y, x)`. -/
@[trust_claim] theorem DiffKernel.gradY_eq_gradX_swap {d : Nat} (K : DiffKernel d)
    (x y : Fin d → Carrier) (i : Fin d) :
    K.gradY x y i = K.gradX y x i := by
  have h1 : HasPartialDerivative (fun z => K.k x z) y i (K.gradY x y i) := K.gradY_spec x y i
  have eqFun : (fun z => K.k x z) = fun z => K.k z x := funext fun z => K.symm x z
  rw [eqFun] at h1
  exact HasPartialDerivative.unique h1 (K.gradX_spec y x i)

/-- Symmetry of `k` forces `∂²_{x_i y_i} k(x, y) = ∂²_{x_i y_i} k(y, x)`. -/
@[trust_claim] theorem DiffKernel.mixedDiag_symm {d : Nat} (K : DiffKernel d)
    (x y : Fin d → Carrier) (i : Fin d) :
    K.mixedDiag x y i = K.mixedDiag y x i := by
  have h1 : HasPartialDerivative (fun z => K.gradY z y i) x i (K.mixedDiag x y i) :=
    K.mixedDiag_spec_x x y i
  have eqFun : (fun z => K.gradY z y i) = fun z => K.gradX y z i :=
    funext fun z => K.gradY_eq_gradX_swap z y i
  rw [eqFun] at h1
  exact HasPartialDerivative.unique h1 (K.mixedDiag_spec_y y x i)

/-- Dot product symmetry on `Fin d → Carrier`. -/
@[trust_claim] theorem dotVector_comm : {d : Nat} → (u v : Fin d → Carrier) →
    FiniteVector.dotVector u v = FiniteVector.dotVector v u
  | 0, _, _ => rfl
  | d + 1, u, v => by
      show add (FiniteVector.dotVector (fun i : Fin d => u i.castSucc) (fun i => v i.castSucc))
          (mul (u (Fin.last d)) (v (Fin.last d))) =
        add (FiniteVector.dotVector (fun i : Fin d => v i.castSucc) (fun i => u i.castSucc))
          (mul (v (Fin.last d)) (u (Fin.last d)))
      rw [dotVector_comm, mul_comm]

/-- Dot product expressed as `finSum` of coordinatewise products. -/
@[trust_claim] theorem dotVector_eq_finSum : {d : Nat} → (u v : Fin d → Carrier) →
    FiniteVector.dotVector u v = finSum (fun i => mul (u i) (v i))
  | 0, _, _ => rfl
  | d + 1, u, v => by
      show add (FiniteVector.dotVector (fun i : Fin d => u i.castSucc) (fun i => v i.castSucc))
          (mul (u (Fin.last d)) (v (Fin.last d))) =
        add (finSum (fun i : Fin d => mul (u i.castSucc) (v i.castSucc)))
          (mul (u (Fin.last d)) (v (Fin.last d)))
      rw [dotVector_eq_finSum]

/-- The Langevin Stein kernel
`u_p(x, y) = ⟨s(x), s(y)⟩ k(x, y) + ⟨s(x), ∇_y k(x, y)⟩ + ⟨∇_x k(x, y), s(y)⟩ + ∑_i ∂²_{x_i y_i} k(x, y)`. -/
@[expose] noncomputable def steinKernel {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) : Carrier :=
  add (add (mul (FiniteVector.dotVector (score x) (score y)) (K.k x y))
           (FiniteVector.dotVector (score x) (K.gradY x y)))
      (add (FiniteVector.dotVector (K.gradX x y) (score y))
           (finSum (K.mixedDiag x y)))

/-- The Stein kernel is symmetric: `u_p(x, y) = u_p(y, x)`. -/
@[trust_claim] theorem steinKernel_symm {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) :
    steinKernel score K x y = steinKernel score K y x := by
  unfold steinKernel
  have h1 : FiniteVector.dotVector (score x) (score y) = FiniteVector.dotVector (score y) (score x) :=
    dotVector_comm (score x) (score y)
  have h2 : K.k x y = K.k y x := K.symm x y
  have h3 : FiniteVector.dotVector (score x) (K.gradY x y) =
      FiniteVector.dotVector (K.gradX y x) (score x) := by
    rw [dotVector_comm]
    congr 1
    funext i
    exact K.gradY_eq_gradX_swap x y i
  have h4 : FiniteVector.dotVector (K.gradX x y) (score y) =
      FiniteVector.dotVector (score y) (K.gradY y x) := by
    rw [dotVector_comm]
    congr 1
    funext i
    exact (K.gradY_eq_gradX_swap y x i).symm
  have h5 : finSum (K.mixedDiag x y) = finSum (K.mixedDiag y x) := by
    congr 1
    funext i
    exact K.mixedDiag_symm x y i
  rw [h1, h2, h3, h4, h5]
  real_grind

/-- The test vector field `ψ_x(y)_i = s_i(x) k(x, y) + ∂_{x_i} k(x, y)` obtained
by applying the Stein operator in `x` to `k(x, y)`. -/
@[expose] noncomputable def steinSliceField {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) (i : Fin d) : Carrier :=
  add (mul (score x i) (K.k x y)) (K.gradX x y i)

/-- Coordinate partial `∂_{y_i} (ψ_x(y)_i) = s_i(x) ∂_{y_i} k(x, y) + ∂²_{x_i y_i} k(x, y)`. -/
@[expose] noncomputable def steinSliceFieldDeriv {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) (i : Fin d) : Carrier :=
  add (mul (score x i) (K.gradY x y i)) (K.mixedDiag x y i)

/-- `steinSliceFieldDeriv` is the exact `y_i`-partial derivative of `steinSliceField`. -/
@[trust_claim] theorem steinSliceField_hasPartial {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) (i : Fin d) :
    HasPartialDerivative (fun z => steinSliceField score K x z i) y i
      (steinSliceFieldDeriv score K x y i) :=
  hasDerivative_add
    (hasDerivative_smul (score x i) (K.gradY_spec x y i))
    (K.mixedDiag_spec_y x y i)

/-- Applying the Stein operator in `y` to `steinSliceField score K x` recovers `u_p(x, y)`. -/
@[trust_claim] theorem steinKernel_eq_steinOp_right {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (K : DiffKernel d) (x y : Fin d → Carrier) :
    steinKernel score K x y =
      steinOp score (steinSliceField score K x) (steinSliceFieldDeriv score K x) y := by
  rw [steinOp_eq_finSum]
  unfold steinKernel steinSliceField steinSliceFieldDeriv
  rw [dotVector_eq_finSum (score x) (score y), dotVector_eq_finSum (score x) (K.gradY x y),
    dotVector_eq_finSum (K.gradX x y) (score y)]
  have factorK : mul (finSum (fun i => mul (score x i) (score y i))) (K.k x y) =
      finSum (fun i => mul (mul (score x i) (score y i)) (K.k x y)) := by
    rw [mul_comm, ← finSum_smul]
    congr 1; funext i; exact mul_comm _ _
  rw [factorK, ← finSum_add, ← finSum_add, ← finSum_add]
  congr 1
  funext i
  real_grind

/-- Zero expectation of `u_p(X, Y)` under `q ⊗ p` whenever each `x`-slice
satisfies Stein's identity for `p` and `u_p` is `(q ⊗ p)`-integrable. -/
@[trust_claim] theorem steinKernel_integral_right_zero {d : Nat}
    {q p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    {K : DiffKernel d}
    (meas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => steinKernel score K xy.1 xy.2))
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod q p pFinite)
      (fun xy => ENNReal.ofReal (abs (steinKernel score K xy.1 xy.2)))))
    (sliceZero : q.AE fun x =>
      HasRealIntegral p (steinOp score (steinSliceField score K x) (steinSliceFieldDeriv score K x)) zero) :
    HasRealIntegral (Measure.prod q p pFinite) (fun xy => steinKernel score K xy.1 xy.2) zero := by
  refine hasRealIntegral_prod_zero q p pFinite meas sizeFinite ?_
  exact sliceZero.mono fun x hx =>
    hx.congr fun y => (steinKernel_eq_steinOp_right score K x y).symm

/-- Zero expectation of `u_p(X, Y)` under `p ⊗ p` (`KSD²(p, p) = 0`). -/
@[trust_claim] theorem steinKernel_integral_zero {d : Nat}
    {p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    {K : DiffKernel d}
    (meas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => steinKernel score K xy.1 xy.2))
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod p p pFinite)
      (fun xy => ENNReal.ofReal (abs (steinKernel score K xy.1 xy.2)))))
    (sliceZero : p.AE fun x =>
      HasRealIntegral p (steinOp score (steinSliceField score K x) (steinSliceFieldDeriv score K x)) zero) :
    HasRealIntegral (Measure.prod p p pFinite) (fun xy => steinKernel score K xy.1 xy.2) zero :=
  steinKernel_integral_right_zero pFinite meas sizeFinite sliceZero

/-- Double Stein IBP score-difference identity: when `q` admits a score `s_q`
satisfying Stein's identity on the kernel slices, `E_{X,Y ~ q}[u_p(X, Y)]` equals
`E_{X,Y ~ q}[⟨s_p(X) - s_q(X), s_p(Y) - s_q(Y)⟩ k(X, Y)]`. -/
@[trust_claim] theorem steinKernel_eq_score_diff_integral {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)}
    (qFinite : Measure.SFinite q)
    {sP sQ : (Fin d → Carrier) → (Fin d → Carrier)}
    {K : DiffKernel d} {val : Carrier}
    (uMeas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => steinKernel sP K xy.1 xy.2))
    (uSizeFinite : ENNReal.Finite (lintegral (Measure.prod q q qFinite)
      (fun xy => ENNReal.ofReal (abs (steinKernel sP K xy.1 xy.2)))))
    (midMeas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2))
        (steinSliceField sP K xy.1 xy.2)))
    (midSizeFinite : ENNReal.Finite (lintegral (Measure.prod q q qFinite)
      (fun xy => ENNReal.ofReal (abs (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2))
        (steinSliceField sP K xy.1 xy.2))))))
    (sliceQRight : q.AE fun x =>
      HasRealIntegral q (steinOp sQ (steinSliceField sP K x) (steinSliceFieldDeriv sP K x)) zero)
    (sliceQLeft : q.AE fun y =>
      HasRealIntegral q
        (steinOp sQ
          (fun x i => mul (sub (sP y i) (sQ y i)) (K.k x y))
          (fun x i => mul (sub (sP y i) (sQ y i)) (K.gradX x y i)))
        zero)
    (diffIntegral : HasRealIntegral (Measure.prod q q qFinite)
      (fun xy => mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
        (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2)) val) :
    HasRealIntegral (Measure.prod q q qFinite) (fun xy => steinKernel sP K xy.1 xy.2) val := by
  have step1Zero : HasRealIntegral (Measure.prod q q qFinite)
      (fun xy => steinOp sQ (steinSliceField sP K xy.1) (steinSliceFieldDeriv sP K xy.1) xy.2) zero := by
    have ptEq : ∀ xy : (Fin d → Carrier) × (Fin d → Carrier),
        steinOp sQ (steinSliceField sP K xy.1) (steinSliceFieldDeriv sP K xy.1) xy.2 =
          sub (steinKernel sP K xy.1 xy.2)
            (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2)) := by
      intro ⟨x, y⟩
      rw [steinKernel_eq_steinOp_right sP K x y, steinOp_eq_finSum, steinOp_eq_finSum,
        dotVector_eq_finSum]
      have subSum : ∀ {n : Nat} (a b : Fin n → Carrier),
          sub (finSum a) (finSum b) = finSum (fun i => sub (a i) (b i)) := by
        intro n a b
        induction n with
        | zero => exact sub_self zero
        | succ m ih =>
            show sub (add (finSum (fun i : Fin m => a i.castSucc)) (a (Fin.last m)))
                (add (finSum (fun i : Fin m => b i.castSucc)) (b (Fin.last m))) =
              add (finSum (fun i : Fin m => sub (a i.castSucc) (b i.castSucc)))
                (sub (a (Fin.last m)) (b (Fin.last m)))
            rw [← ih]
            real_grind
      rw [subSum]
      congr 1; funext i; unfold subVector; real_grind
    have m1 : MeasurableMap
        (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
        (fun xy => steinOp sQ (steinSliceField sP K xy.1) (steinSliceFieldDeriv sP K xy.1) xy.2) := by
      have eqF : (fun xy : (Fin d → Carrier) × (Fin d → Carrier) =>
            steinOp sQ (steinSliceField sP K xy.1) (steinSliceFieldDeriv sP K xy.1) xy.2) =
          fun xy => sub (steinKernel sP K xy.1 xy.2)
            (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2)) :=
        funext ptEq
      rw [eqF]
      exact fun {set} hset => measurable_sub uMeas midMeas hset
    have s1 : ENNReal.Finite (lintegral (Measure.prod q q qFinite)
        (fun xy => ENNReal.ofReal (abs (steinOp sQ (steinSliceField sP K xy.1)
          (steinSliceFieldDeriv sP K xy.1) xy.2)))) := by
      have leSum : ∀ xy : (Fin d → Carrier) × (Fin d → Carrier),
          ENNReal.le (ENNReal.ofReal (abs (steinOp sQ (steinSliceField sP K xy.1)
              (steinSliceFieldDeriv sP K xy.1) xy.2)))
            (ENNReal.add (ENNReal.ofReal (abs (steinKernel sP K xy.1 xy.2)))
              (ENNReal.ofReal (abs (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2))
                (steinSliceField sP K xy.1 xy.2))))) := fun xy => by
        rw [ptEq xy, ← ENNReal.ofReal_add (abs_nonnegative _) (abs_nonnegative _)]
        apply ENNReal.ofReal_monotone
        have tri := abs_add_le (steinKernel sP K xy.1 xy.2)
          (neg (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2)))
        rwa [← sub_eq_add_neg, abs_neg] at tri
      refine ENNReal.finite_of_le (lintegral_mono _ leSum) ?_
      rw [lintegral_add _ (abs_measurable uMeas) (abs_measurable midMeas)]
      exact ENNReal.add_finite uSizeFinite midSizeFinite
    exact hasRealIntegral_prod_zero q q qFinite m1 s1 sliceQRight
  have step2Zero : HasRealIntegral (Measure.prod q q qFinite)
      (fun xy => steinOp sQ
        (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
        (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1) zero := by
    have ptEq : ∀ xy : (Fin d → Carrier) × (Fin d → Carrier),
        steinOp sQ
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1 =
        sub (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2))
          (mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
            (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2)) := by
      intro ⟨x, y⟩
      rw [steinOp_eq_finSum, dotVector_eq_finSum, dotVector_eq_finSum]
      have factorK : mul (finSum (fun i => mul (subVector (sP x) (sQ x) i) (subVector (sP y) (sQ y) i))) (K.k x y) =
          finSum (fun i => mul (mul (subVector (sP x) (sQ x) i) (subVector (sP y) (sQ y) i)) (K.k x y)) := by
        rw [mul_comm, ← finSum_smul]
        congr 1; funext i; exact mul_comm _ _
      rw [factorK]
      have subSum : ∀ {n : Nat} (a b : Fin n → Carrier),
          sub (finSum a) (finSum b) = finSum (fun i => sub (a i) (b i)) := by
        intro n a b
        induction n with
        | zero => exact sub_self zero
        | succ m ih =>
            show sub (add (finSum (fun i : Fin m => a i.castSucc)) (a (Fin.last m)))
                (add (finSum (fun i : Fin m => b i.castSucc)) (b (Fin.last m))) =
              add (finSum (fun i : Fin m => sub (a i.castSucc) (b i.castSucc)))
                (sub (a (Fin.last m)) (b (Fin.last m)))
            rw [← ih]
            real_grind
      rw [subSum]
      congr 1; funext i; unfold subVector steinSliceField; real_grind
    have m2 : MeasurableMap
        (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
        (fun xy => steinOp sQ
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1) := by
      have eqF : (fun xy : (Fin d → Carrier) × (Fin d → Carrier) =>
            steinOp sQ
              (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
              (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1) =
          fun xy => sub (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2))
            (mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
              (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2)) :=
        funext ptEq
      rw [eqF]
      exact fun {set} hset => measurable_sub midMeas diffIntegral.measurable hset
    have diffSize : ENNReal.Finite (lintegral (Measure.prod q q qFinite)
        (fun xy => ENNReal.ofReal (abs (mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
          (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2))))) :=
      Exists.elim diffIntegral fun parts _ => parts.lintegral_abs_finite
    have s2 : ENNReal.Finite (lintegral (Measure.prod q q qFinite)
        (fun xy => ENNReal.ofReal (abs (steinOp sQ
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
          (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1)))) := by
      have leSum : ∀ xy : (Fin d → Carrier) × (Fin d → Carrier),
          ENNReal.le (ENNReal.ofReal (abs (steinOp sQ
              (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.k x xy.2))
              (fun x i => mul (sub (sP xy.2 i) (sQ xy.2 i)) (K.gradX x xy.2 i)) xy.1)))
            (ENNReal.add (ENNReal.ofReal (abs (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2))
                (steinSliceField sP K xy.1 xy.2))))
              (ENNReal.ofReal (abs (mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
                (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2))))) := fun xy => by
        rw [ptEq xy, ← ENNReal.ofReal_add (abs_nonnegative _) (abs_nonnegative _)]
        apply ENNReal.ofReal_monotone
        have tri := abs_add_le
          (FiniteVector.dotVector (subVector (sP xy.2) (sQ xy.2)) (steinSliceField sP K xy.1 xy.2))
          (neg (mul (FiniteVector.dotVector (subVector (sP xy.1) (sQ xy.1))
            (subVector (sP xy.2) (sQ xy.2))) (K.k xy.1 xy.2)))
        rwa [← sub_eq_add_neg, abs_neg] at tri
      refine ENNReal.finite_of_le (lintegral_mono _ leSum) ?_
      rw [lintegral_add _ (abs_measurable midMeas) (abs_measurable diffIntegral.measurable)]
      exact ENNReal.add_finite midSizeFinite diffSize
    exact hasRealIntegral_prod_swap_zero q q qFinite qFinite m2 s2 sliceQLeft
  have combined := (step1Zero.add step2Zero).add diffIntegral
  rw [add_zero, zero_add] at combined
  refine combined.congr fun ⟨x, y⟩ => ?_
  rw [steinKernel_eq_steinOp_right sP K x y, steinOp_eq_finSum, steinOp_eq_finSum,
    steinOp_eq_finSum, dotVector_eq_finSum]
  have factorK : mul (finSum (fun i => mul (subVector (sP x) (sQ x) i) (subVector (sP y) (sQ y) i))) (K.k x y) =
      finSum (fun i => mul (mul (subVector (sP x) (sQ x) i) (subVector (sP y) (sQ y) i)) (K.k x y)) := by
    rw [mul_comm, ← finSum_smul]
    congr 1; funext i; exact mul_comm _ _
  rw [factorK, ← finSum_add, ← finSum_add]
  congr 1; funext i; unfold subVector steinSliceField steinSliceFieldDeriv; real_grind

/-- Double sum of an inner product equals the squared norm of the vector sum:
`∑_a ∑_b ⟨g(x_a), g(x_b)⟩ = ‖∑_a g(x_a)‖² ≥ 0`. -/
@[trust_claim] theorem vStatSum_dotVector_eq_sqNorm {α : Type} {d : Nat} (n : Nat)
    (g : α → Fin d → Carrier) (xs : Fin n → α) :
    vStatSum n (fun x y => FiniteVector.dotVector (g x) (g y)) xs =
      sqNorm (fun i => additiveLaws.listSum ((List.finRange n).map fun a => g (xs a) i)) := by
  have listSum_finSum : ∀ {m : Nat} (l : List (Fin n)) (F : Fin n → Fin m → Carrier),
      additiveLaws.listSum (l.map fun a => finSum (F a)) =
        finSum (fun i => additiveLaws.listSum (l.map fun a => F a i)) := by
    intro m l F
    induction l with
    | nil => exact finSum_zero.symm
    | cons a t ih =>
        show add (finSum (F a)) (additiveLaws.listSum (t.map fun b => finSum (F b))) =
          finSum (fun i => add (F a i) (additiveLaws.listSum (t.map fun b => F b i)))
        rw [ih, finSum_add]
  have listSum_mul_left : ∀ (l : List (Fin n)) (c : Carrier) (f : Fin n → Carrier),
      additiveLaws.listSum (l.map fun b => mul c (f b)) =
        mul c (additiveLaws.listSum (l.map f)) := by
    intro l c f
    induction l with
    | nil => exact (mul_zero c).symm
    | cons a t ih =>
        show add (mul c (f a)) (additiveLaws.listSum (t.map fun b => mul c (f b))) =
          mul c (add (f a) (additiveLaws.listSum (t.map f)))
        rw [ih, mul_add]
  have listSum_mul_right : ∀ (l : List (Fin n)) (c : Carrier) (f : Fin n → Carrier),
      additiveLaws.listSum (l.map fun a => mul (f a) c) =
        mul (additiveLaws.listSum (l.map f)) c := by
    intro l c f
    induction l with
    | nil => exact (zero_mul c).symm
    | cons a t ih =>
        show add (mul (f a) c) (additiveLaws.listSum (t.map fun b => mul (f b) c)) =
          mul (add (f a) (additiveLaws.listSum (t.map f))) c
        rw [ih, add_mul]
  unfold vStatSum sqNorm
  rw [dotVector_eq_finSum]
  have inner : ∀ a : Fin n,
      additiveLaws.listSum ((List.finRange n).map fun b => FiniteVector.dotVector (g (xs a)) (g (xs b))) =
        finSum (fun i => mul (g (xs a) i) (additiveLaws.listSum ((List.finRange n).map fun b => g (xs b) i))) := by
    intro a
    have eq1 : (List.finRange n).map (fun b => FiniteVector.dotVector (g (xs a)) (g (xs b))) =
        (List.finRange n).map (fun b => finSum (fun i => mul (g (xs a) i) (g (xs b) i))) := by
      apply List.map_congr_left
      intro b _
      exact dotVector_eq_finSum (g (xs a)) (g (xs b))
    rw [eq1, listSum_finSum]
    congr 1; funext i
    exact listSum_mul_left (List.finRange n) (g (xs a) i) (fun b => g (xs b) i)
  have eq2 : (List.finRange n).map (fun a =>
        additiveLaws.listSum ((List.finRange n).map fun b => FiniteVector.dotVector (g (xs a)) (g (xs b)))) =
      (List.finRange n).map (fun a =>
        finSum (fun i => mul (g (xs a) i) (additiveLaws.listSum ((List.finRange n).map fun b => g (xs b) i)))) := by
    apply List.map_congr_left
    intro a _
    exact inner a
  rw [eq2, listSum_finSum]
  congr 1; funext i
  exact listSum_mul_right (List.finRange n) _ (fun a => g (xs a) i)

/-- Integral-feature V-statistic non-negativity: whenever `u(x, y) = ∫_Ω ⟨g(ω, x), g(ω, y)⟩ dρ(ω)`
for a measure `ρ`, the V-statistic of `u` is nonnegative on every finite sample. -/
@[trust_claim] theorem vStatistic_nonneg_of_integral_features {α Ω : Type} {ωSpace : Space Ω}
    {d : Nat} {ρ : Measure ωSpace} {u : α → α → Carrier} {g : Ω → α → Fin d → Carrier}
    (rep : ∀ x y, HasRealIntegral ρ (fun ω => FiniteVector.dotVector (g ω x) (g ω y)) (u x y))
    (n : Nat) (xs : Fin n → α) :
    le zero (vStatistic n u xs) := by
  have listSumInt : ∀ {β : Type} (l : List β) (F : β → Ω → Carrier) (V : β → Carrier),
      (∀ b, b ∈ l → HasRealIntegral ρ (F b) (V b)) →
      HasRealIntegral ρ (fun ω => additiveLaws.listSum (l.map fun b => F b ω))
        (additiveLaws.listSum (l.map V)) := by
    intro β l F V hF
    induction l with
    | nil =>
        refine HasRealIntegral.of_lintegral_ofReal (MeasurableMap.constant ωSpace borel zero)
          (fun _ => le_refl zero) (le_refl zero) ?_
        show lintegral ρ (fun _ => ENNReal.ofReal zero) = ENNReal.ofReal zero
        rw [ENNReal.ofReal_zero, lintegral_zero]
    | cons a t ih =>
        exact (hF a (List.mem_cons_self ..)).add (ih fun b hb => hF b (List.mem_cons_of_mem _ hb))
  have vInt : HasRealIntegral ρ
      (fun ω => vStatSum n (fun x y => FiniteVector.dotVector (g ω x) (g ω y)) xs)
      (vStatSum n u xs) := by
    unfold vStatSum
    refine listSumInt (List.finRange n) _ _ fun i _ => ?_
    exact listSumInt (List.finRange n) _ _ fun j _ => rep (xs i) (xs j)
  have nonnegSum : le zero (vStatSum n u xs) := by
    refine vInt.value_nonnegative fun ω => ?_
    rw [vStatSum_dotVector_eq_sqNorm]
    exact sqNorm_nonneg _
  unfold vStatistic
  have denomNonneg : le zero (selection.ofRat ((n * n : Nat) : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg
  exact div_nonnegative nonnegSum denomNonneg

/-- Integral-feature population KSD² non-negativity: whenever
`u(x, y) = ∫_Ω ⟨g(ω, x), g(ω, y)⟩ dρ(ω)` with `q`-integrable features and
jointly `((q ⊗ q) ⊗ ρ)`-integrable inner products, `E_{X,Y ~ q}[u(X, Y)] ≥ 0`. -/
@[trust_claim] theorem ksd_nonneg_of_integral_features {α Ω : Type} {space : Space α}
    {ωSpace : Space Ω} {d : Nat}
    {q : Measure space} {ρ : Measure ωSpace}
    (qSF : Measure.SFinite q) (ρSF : Measure.SFinite ρ)
    {u : α → α → Carrier} {g : Ω → α → Fin d → Carrier}
    {μ : Ω → Fin d → Carrier} {ksdVal : Carrier}
    (uRep : ∀ x y, HasRealIntegral ρ (fun ω => FiniteVector.dotVector (g ω x) (g ω y)) (u x y))
    (gMean : ∀ ω i, HasRealIntegral q (fun x => g ω x i) (μ ω i))
    (jointMeas : MeasurableMap (Space.product (Space.product space space) ωSpace) borel
      (fun p => FiniteVector.dotVector (g p.2 p.1.1) (g p.2 p.1.2)))
    (jointFinite : ENNReal.Finite (lintegral (Measure.prod (Measure.prod q q qSF) ρ ρSF)
      (fun p => ENNReal.ofReal (abs (FiniteVector.dotVector (g p.2 p.1.1) (g p.2 p.1.2))))))
    (sqNormMeas : MeasurableMap ωSpace borel (fun ω => sqNorm (μ ω)))
    (ksdInt : HasRealIntegral (Measure.prod q q qSF) (fun xy => u xy.1 xy.2) ksdVal) :
    le zero ksdVal := by
  have outer1 : HasRealIntegral (Measure.prod (Measure.prod q q qSF) ρ ρSF)
      (fun p => FiniteVector.dotVector (g p.2 p.1.1) (g p.2 p.1.2)) ksdVal :=
    hasRealIntegral_prod (Measure.prod q q qSF) ρ ρSF jointMeas jointFinite
      (Measure.ae_of_forall fun xy => uRep xy.1 xy.2) ksdInt
  have swapEq : Measure.prod (Measure.prod q q qSF) ρ ρSF =
      (Measure.prod ρ (Measure.prod q q qSF) (Measure.SFinite.prod qSF qSF)).map
        (fun p => (p.2, p.1)) (Space.swap_measurable ωSpace (Space.product space space)) :=
    (Measure.prod_swap ρSF (Measure.SFinite.prod qSF qSF)).symm
  have swappedInt : HasRealIntegral
      (Measure.prod ρ (Measure.prod q q qSF) (Measure.SFinite.prod qSF qSF))
      (fun p => FiniteVector.dotVector (g p.1 p.2.1) (g p.1 p.2.2)) ksdVal := by
    rw [swapEq] at outer1
    exact hasRealIntegral_of_map _ _ _ outer1
  have prodPairMean : ∀ ω : Ω,
      HasRealIntegral (Measure.prod q q qSF)
        (fun xy => FiniteVector.dotVector (g ω xy.1) (g ω xy.2)) (sqNorm (μ ω)) := by
    intro ω
    have coordProd : ∀ i : Fin d, HasRealIntegral (Measure.prod q q qSF)
        (fun xy => mul (g ω xy.1 i) (g ω xy.2 i)) (mul (μ ω i) (μ ω i)) := by
      intro i
      have hi := gMean ω i
      have gMeas : MeasurableMap space borel (fun x => g ω x i) := hi.measurable
      have prodMeas : MeasurableMap (Space.product space space) borel
          (fun xy => mul (g ω xy.1 i) (g ω xy.2 i)) :=
        measurable_mul (MeasurableMap.comp gMeas (Space.first_measurable space space))
          (MeasurableMap.comp gMeas (Space.second_measurable space space))
      have hiAbs : ENNReal.Finite (lintegral q (fun x => ENNReal.ofReal (abs (g ω x i)))) :=
        Exists.elim hi fun parts _ => parts.lintegral_abs_finite
      have prodAbsFin : ENNReal.Finite (lintegral (Measure.prod q q qSF)
          (fun xy => ENNReal.ofReal (abs (mul (g ω xy.1 i) (g ω xy.2 i))))) := by
        rw [lintegral_prod q q qSF (abs_measurable prodMeas)]
        have innerEq : (fun x => lintegral q (fun y => ENNReal.ofReal (abs (mul (g ω x i) (g ω y i))))) =
            fun x => ENNReal.mul (ENNReal.ofReal (abs (g ω x i)))
              (lintegral q (fun y => ENNReal.ofReal (abs (g ω y i)))) := by
          funext x
          have eqMul : (fun y => ENNReal.ofReal (abs (mul (g ω x i) (g ω y i)))) =
              fun y => ENNReal.mul (ENNReal.ofReal (abs (g ω x i))) (ENNReal.ofReal (abs (g ω y i))) := by
            funext y
            rw [abs_mul, ofReal_mul (abs_nonnegative _) (abs_nonnegative _)]
          rw [eqMul, lintegral_smul q _ (abs_measurable gMeas)]
        rw [innerEq]
        have commEq : (fun x => ENNReal.mul (ENNReal.ofReal (abs (g ω x i)))
              (lintegral q (fun y => ENNReal.ofReal (abs (g ω y i))))) =
            fun x => ENNReal.mul (lintegral q (fun y => ENNReal.ofReal (abs (g ω y i))))
              (ENNReal.ofReal (abs (g ω x i))) :=
          funext fun x => ENNReal.mul_comm _ _
        rw [commEq, lintegral_smul q _ (abs_measurable gMeas)]
        exact ENNReal.mul_finite hiAbs hiAbs
      refine hasRealIntegral_prod q q qSF prodMeas prodAbsFin
        (Measure.ae_of_forall fun x => hi.smul (g ω x i)) ?_
      have scaled := hi.smul (μ ω i)
      rw [mul_comm] at scaled
      exact scaled.congr fun x => mul_comm (μ ω i) (g ω x i)
    have summed := hasRealIntegral_finSum coordProd
    unfold sqNorm
    rw [dotVector_eq_finSum]
    exact summed.congr fun xy => (dotVector_eq_finSum (g ω xy.1) (g ω xy.2)).symm
  have swappedSize : ENNReal.Finite (lintegral ρ (fun ω =>
      lintegral (Measure.prod q q qSF)
        (fun xy => ENNReal.ofReal (abs (FiniteVector.dotVector (g ω xy.1) (g ω xy.2)))))) := by
    rw [← lintegral_prod ρ (Measure.prod q q qSF) (Measure.SFinite.prod qSF qSF)
      (abs_measurable swappedInt.measurable)]
    exact Exists.elim swappedInt fun parts _ => parts.lintegral_abs_finite
  have rhoSqNorm : HasRealIntegral ρ (fun ω => sqNorm (μ ω)) ksdVal := by
    have bindSize : ENNReal.Finite (lintegral ρ (fun ω =>
        lintegral (Measure.prod q q qSF)
          (fun xy => ENNReal.ofReal (abs (FiniteVector.dotVector (g ω xy.1) (g ω xy.2)))))) :=
      swappedSize
    have sqBound : ∀ ω : Ω, le (abs (sqNorm (μ ω)))
        (ENNReal.toReal (lintegral (Measure.prod q q qSF)
          (fun xy => ENNReal.ofReal (abs (FiniteVector.dotVector (g ω xy.1) (g ω xy.2)))))) := by
      intro ω
      obtain ⟨parts, same⟩ := prodPairMean ω
      have leAbs := parts.abs_value_le
      rw [same] at leAbs
      exact (ENNReal.ofReal_le_iff_le_toReal parts.lintegral_abs_finite).mp leAbs
    have sqSizeFin : ENNReal.Finite (lintegral ρ (fun ω => ENNReal.ofReal (abs (sqNorm (μ ω))))) := by
      refine ENNReal.finite_of_le (lintegral_mono ρ fun ω => ?_) bindSize
      obtain ⟨parts, same⟩ := prodPairMean ω
      have leAbs := parts.abs_value_le
      rwa [same] at leAbs
    let sqIntParts := IntegralParts.ofSizeFinite sqNormMeas sqSizeFin
    have reBuilt : HasRealIntegral
        (Measure.prod ρ (Measure.prod q q qSF) (Measure.SFinite.prod qSF qSF))
        (fun p => FiniteVector.dotVector (g p.1 p.2.1) (g p.1 p.2.2)) sqIntParts.value :=
      hasRealIntegral_prod ρ (Measure.prod q q qSF) (Measure.SFinite.prod qSF qSF)
        swappedInt.measurable (Exists.elim swappedInt fun parts _ => parts.lintegral_abs_finite)
        (Measure.ae_of_forall prodPairMean) ⟨sqIntParts, rfl⟩
    have eqVal : sqIntParts.value = ksdVal := reBuilt.unique swappedInt
    exact ⟨sqIntParts, eqVal⟩
  exact rhoSqNorm.value_nonnegative fun ω => sqNorm_nonneg (μ ω)

/-- Finite feature-map kernel `k(x, y) = ∑_{r : Fin m} φ_r(x) φ_r(y)`. -/
structure FeatureKernel (d m : Nat) where
  phi : Fin m → (Fin d → Carrier) → Carrier
  gradPhi : Fin m → (Fin d → Carrier) → (Fin d → Carrier)
  hasPartial : ∀ r x i, HasPartialDerivative (phi r) x i (gradPhi r x i)

/-- Differentiable symmetric kernel induced by a finite feature map. -/
@[expose] noncomputable def FeatureKernel.toDiffKernel {d m : Nat}
    (F : FeatureKernel d m) : DiffKernel d where
  k x y := finSum fun r => mul (F.phi r x) (F.phi r y)
  gradX x y i := finSum fun r => mul (F.gradPhi r x i) (F.phi r y)
  gradY x y i := finSum fun r => mul (F.phi r x) (F.gradPhi r y i)
  mixedDiag x y i := finSum fun r => mul (F.gradPhi r x i) (F.gradPhi r y i)
  symm x y := by
    congr 1; funext r; exact mul_comm _ _
  gradX_spec x y i := by
    have step : ∀ {k : Nat} (f df : Fin k → (Fin d → Carrier) → Carrier),
        (∀ r, HasPartialDerivative (f r) x i (df r x)) →
        HasPartialDerivative (fun z => finSum fun r => f r z) x i (finSum fun r => df r x) := by
      intro k f df hdf
      induction k with
      | zero => exact hasDerivative_const zero (x i)
      | succ k' ih =>
          exact hasDerivative_add
            (ih (fun r => f r.castSucc) (fun r => df r.castSucc) (fun r => hdf r.castSucc))
            (hdf (Fin.last k'))
    exact step (fun r z => mul (F.phi r z) (F.phi r y))
      (fun r z => mul (F.gradPhi r z i) (F.phi r y))
      (fun r => by
        have h := hasDerivative_smul (F.phi r y) (F.hasPartial r x i)
        rw [mul_comm (F.phi r y)] at h
        have eqF : (fun t => mul (F.phi r y) (F.phi r (updateCoord x i t))) =
            fun t => mul (F.phi r (updateCoord x i t)) (F.phi r y) :=
          funext fun t => mul_comm _ _
        rwa [eqF] at h)
  gradY_spec x y i := by
    have step : ∀ {k : Nat} (f df : Fin k → (Fin d → Carrier) → Carrier),
        (∀ r, HasPartialDerivative (f r) y i (df r y)) →
        HasPartialDerivative (fun z => finSum fun r => f r z) y i (finSum fun r => df r y) := by
      intro k f df hdf
      induction k with
      | zero => exact hasDerivative_const zero (y i)
      | succ k' ih =>
          exact hasDerivative_add
            (ih (fun r => f r.castSucc) (fun r => df r.castSucc) (fun r => hdf r.castSucc))
            (hdf (Fin.last k'))
    exact step (fun r z => mul (F.phi r x) (F.phi r z))
      (fun r z => mul (F.phi r x) (F.gradPhi r z i))
      (fun r => hasDerivative_smul (F.phi r x) (F.hasPartial r y i))
  mixedDiag_spec_x x y i := by
    have step : ∀ {k : Nat} (f df : Fin k → (Fin d → Carrier) → Carrier),
        (∀ r, HasPartialDerivative (f r) x i (df r x)) →
        HasPartialDerivative (fun z => finSum fun r => f r z) x i (finSum fun r => df r x) := by
      intro k f df hdf
      induction k with
      | zero => exact hasDerivative_const zero (x i)
      | succ k' ih =>
          exact hasDerivative_add
            (ih (fun r => f r.castSucc) (fun r => df r.castSucc) (fun r => hdf r.castSucc))
            (hdf (Fin.last k'))
    exact step (fun r z => mul (F.phi r z) (F.gradPhi r y i))
      (fun r z => mul (F.gradPhi r z i) (F.gradPhi r y i))
      (fun r => by
        have h := hasDerivative_smul (F.gradPhi r y i) (F.hasPartial r x i)
        rw [mul_comm (F.gradPhi r y i)] at h
        have eqF : (fun t => mul (F.gradPhi r y i) (F.phi r (updateCoord x i t))) =
            fun t => mul (F.phi r (updateCoord x i t)) (F.gradPhi r y i) :=
          funext fun t => mul_comm _ _
        rwa [eqF] at h)
  mixedDiag_spec_y x y i := by
    have step : ∀ {k : Nat} (f df : Fin k → (Fin d → Carrier) → Carrier),
        (∀ r, HasPartialDerivative (f r) y i (df r y)) →
        HasPartialDerivative (fun z => finSum fun r => f r z) y i (finSum fun r => df r y) := by
      intro k f df hdf
      induction k with
      | zero => exact hasDerivative_const zero (y i)
      | succ k' ih =>
          exact hasDerivative_add
            (ih (fun r => f r.castSucc) (fun r => df r.castSucc) (fun r => hdf r.castSucc))
            (hdf (Fin.last k'))
    exact step (fun r z => mul (F.gradPhi r x i) (F.phi r z))
      (fun r z => mul (F.gradPhi r x i) (F.gradPhi r z i))
      (fun r => hasDerivative_smul (F.gradPhi r x i) (F.hasPartial r y i))

/-- Stein-transformed feature `g_r(x)_i = s_i(x) φ_r(x) + ∂_i φ_r(x)`. -/
@[expose] noncomputable def FeatureKernel.steinFeature {d m : Nat} (F : FeatureKernel d m)
    (score : (Fin d → Carrier) → (Fin d → Carrier)) (r : Fin m) (x : Fin d → Carrier)
    (i : Fin d) : Carrier :=
  add (mul (score x i) (F.phi r x)) (F.gradPhi r x i)

private theorem finSum_swap : {m d : Nat} → (M : Fin m → Fin d → Carrier) →
    finSum (fun r => finSum (fun i => M r i)) = finSum (fun i => finSum (fun r => M r i))
  | 0, _, _ => finSum_zero.symm
  | m + 1, d, M => by
      show add (finSum (fun r : Fin m => finSum (fun i => M r.castSucc i)))
          (finSum (fun i => M (Fin.last m) i)) =
        finSum (fun i => add (finSum (fun r : Fin m => M r.castSucc i)) (M (Fin.last m) i))
      rw [finSum_swap, finSum_add]

/-- Exact positive-semidefinite factorization of the Stein kernel for any finite
feature kernel: `u_p(x, y) = ∑_r ⟨g_r(x), g_r(y)⟩`. -/
@[trust_claim] theorem steinKernel_of_features {d m : Nat} (F : FeatureKernel d m)
    (score : (Fin d → Carrier) → (Fin d → Carrier)) (x y : Fin d → Carrier) :
    steinKernel score F.toDiffKernel x y =
      finSum (fun r => FiniteVector.dotVector (F.steinFeature score r x) (F.steinFeature score r y)) := by
  unfold steinKernel FeatureKernel.toDiffKernel FeatureKernel.steinFeature
  rw [dotVector_eq_finSum (score x) (score y), dotVector_eq_finSum (score x),
    dotVector_eq_finSum _ (score y)]
  have factor1 : mul (finSum (fun i => mul (score x i) (score y i)))
      (finSum (fun r => mul (F.phi r x) (F.phi r y))) =
      finSum (fun r => finSum (fun i => mul (mul (score x i) (F.phi r x)) (mul (score y i) (F.phi r y)))) := by
    rw [← finSum_smul]
    congr 1; funext r
    rw [mul_comm, ← finSum_smul]
    congr 1; funext i; real_grind
  have factor2 : finSum (fun i => mul (score x i) (finSum (fun r => mul (F.phi r x) (F.gradPhi r y i)))) =
      finSum (fun r => finSum (fun i => mul (mul (score x i) (F.phi r x)) (F.gradPhi r y i))) := by
    rw [← finSum_swap]
    congr 1; funext i
    rw [← finSum_smul]
    congr 1; funext r; real_grind
  have factor3 : finSum (fun i => mul (finSum (fun r => mul (F.gradPhi r x i) (F.phi r y))) (score y i)) =
      finSum (fun r => finSum (fun i => mul (F.gradPhi r x i) (mul (score y i) (F.phi r y)))) := by
    rw [← finSum_swap]
    congr 1; funext i
    rw [mul_comm, ← finSum_smul]
    congr 1; funext r; real_grind
  have factor4 : finSum (fun i => finSum (fun r => mul (F.gradPhi r x i) (F.gradPhi r y i))) =
      finSum (fun r => finSum (fun i => mul (F.gradPhi r x i) (F.gradPhi r y i))) :=
    (finSum_swap (fun r i => mul (F.gradPhi r x i) (F.gradPhi r y i))).symm
  rw [factor1, factor2, factor3, factor4, ← finSum_add, ← finSum_add, ← finSum_add]
  congr 1; funext r
  rw [dotVector_eq_finSum, ← finSum_add, ← finSum_add, ← finSum_add]
  congr 1; funext i
  real_grind

/-- Finite-sample V-statistic non-negativity for any finite feature kernel. -/
@[trust_claim] theorem vStatistic_nonneg_of_features {d m : Nat} (F : FeatureKernel d m)
    (score : (Fin d → Carrier) → (Fin d → Carrier)) (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (steinKernel score F.toDiffKernel) xs) := by
  let ρ : Measure (Space.discrete (Fin m)) :=
    (List.finRange m).foldr (fun r acc => Measure.add (Measure.dirac (Space.discrete (Fin m)) r) acc)
      (Measure.zero (Space.discrete (Fin m)))
  have countInt : ∀ (h : Fin m → Carrier),
      HasRealIntegral ρ h (finSum h) := by
    intro h
    have foldInt : ∀ (l : List (Fin m)),
        HasRealIntegral
          (l.foldr (fun r acc => Measure.add (Measure.dirac (Space.discrete (Fin m)) r) acc)
            (Measure.zero (Space.discrete (Fin m))))
          h (additiveLaws.listSum (l.map h)) := by
      intro l
      induction l with
      | nil => exact zero_hasRealIntegral (MeasurableMap.from_discrete borel h)
      | cons r t ih =>
          exact add_hasRealIntegral
            (hasRealIntegral_dirac (Space.discrete (Fin m)) r (MeasurableMap.from_discrete borel h)) ih
    have eqSum : ∀ {k : Nat} (v : Fin k → Carrier),
        additiveLaws.listSum ((List.finRange k).map v) = finSum v := by
      intro k v
      induction k with
      | zero => rfl
      | succ k' ih =>
          have hSplit : List.finRange (k' + 1) =
              (List.finRange k').map Fin.castSucc ++ [Fin.last k'] := by
            apply List.ext_getElem
            · simp
            · intro idx h1 h2
              simp only [List.getElem_finRange]
              by_cases hlt : idx < k'
              · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
                rfl
              · have heq : idx = k' := by simp at h1; omega
                subst heq
                rw [List.getElem_append_right (by simp)]
                simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
                exact Fin.ext rfl
          rw [hSplit, List.map_append, List.map_map, listSum_append]
          show add (additiveLaws.listSum ((List.finRange k').map fun i => v i.castSucc))
              (add (v (Fin.last k')) zero) =
            add (finSum (fun i : Fin k' => v i.castSucc)) (v (Fin.last k'))
          rw [ih, add_zero]
    have hRes := foldInt (List.finRange m)
    rwa [eqSum h] at hRes
  exact vStatistic_nonneg_of_integral_features (ρ := ρ)
    (g := fun r x => F.steinFeature score r x)
    (fun x y => by
      rw [steinKernel_of_features F score x y]
      exact countInt (fun r => FiniteVector.dotVector (F.steinFeature score r x) (F.steinFeature score r y)))
    n xs

/-- Population KSD² equals `∑_r ‖E_q[g_r(X)]‖² ≥ 0` for any finite feature kernel. -/
@[trust_claim] theorem ksd_nonneg_of_features {d m : Nat} (F : FeatureKernel d m)
    {q : Measure (Space.pi fun _ : Fin d => borel)} (qSF : Measure.SFinite q)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    {μ : Fin m → Fin d → Carrier}
    (featInt : ∀ r i, HasRealIntegral q (fun x => F.steinFeature score r x i) (μ r i)) :
    HasRealIntegral (Measure.prod q q qSF) (fun xy => steinKernel score F.toDiffKernel xy.1 xy.2)
      (finSum fun r => sqNorm (μ r)) ∧
    le zero (finSum fun r => sqNorm (μ r)) := by
  have prodTerm : ∀ (r : Fin m) (i : Fin d),
      HasRealIntegral (Measure.prod q q qSF)
        (fun xy => mul (F.steinFeature score r xy.1 i) (F.steinFeature score r xy.2 i))
        (mul (μ r i) (μ r i)) := by
    intro r i
    have hi := featInt r i
    have gMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel
        (fun x => F.steinFeature score r x i) := hi.measurable
    have pMeas : MeasurableMap
        (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
        (fun xy => mul (F.steinFeature score r xy.1 i) (F.steinFeature score r xy.2 i)) :=
      measurable_mul (MeasurableMap.comp gMeas (Space.first_measurable _ _))
        (MeasurableMap.comp gMeas (Space.second_measurable _ _))
    have hiAbs : ENNReal.Finite (lintegral q (fun x => ENNReal.ofReal (abs (F.steinFeature score r x i)))) :=
      Exists.elim hi fun parts _ => parts.lintegral_abs_finite
    have pSize : ENNReal.Finite (lintegral (Measure.prod q q qSF)
        (fun xy => ENNReal.ofReal (abs (mul (F.steinFeature score r xy.1 i) (F.steinFeature score r xy.2 i))))) := by
      rw [lintegral_prod q q qSF (abs_measurable pMeas)]
      have innerEq : (fun x => lintegral q (fun y => ENNReal.ofReal (abs (mul (F.steinFeature score r x i)
            (F.steinFeature score r y i))))) =
          fun x => ENNReal.mul (lintegral q (fun y => ENNReal.ofReal (abs (F.steinFeature score r y i))))
            (ENNReal.ofReal (abs (F.steinFeature score r x i))) := by
        funext x
        have eqMul : (fun y => ENNReal.ofReal (abs (mul (F.steinFeature score r x i) (F.steinFeature score r y i)))) =
            fun y => ENNReal.mul (ENNReal.ofReal (abs (F.steinFeature score r x i)))
              (ENNReal.ofReal (abs (F.steinFeature score r y i))) := by
          funext y; rw [abs_mul, ofReal_mul (abs_nonnegative _) (abs_nonnegative _)]
        rw [eqMul, lintegral_smul q _ (abs_measurable gMeas), ENNReal.mul_comm]
      rw [innerEq, lintegral_smul q _ (abs_measurable gMeas)]
      exact ENNReal.mul_finite hiAbs hiAbs
    refine hasRealIntegral_prod q q qSF pMeas pSize
      (Measure.ae_of_forall fun x => hi.smul (F.steinFeature score r x i)) ?_
    have scaled := hi.smul (μ r i)
    rw [mul_comm] at scaled
    exact scaled.congr fun x => mul_comm (μ r i) (F.steinFeature score r x i)
  have perFeature : ∀ r : Fin m, HasRealIntegral (Measure.prod q q qSF)
      (fun xy => FiniteVector.dotVector (F.steinFeature score r xy.1) (F.steinFeature score r xy.2))
      (sqNorm (μ r)) := fun r => by
    have s := hasRealIntegral_finSum (prodTerm r)
    unfold sqNorm
    rw [dotVector_eq_finSum]
    exact s.congr fun xy => (dotVector_eq_finSum _ _).symm
  have total := (hasRealIntegral_finSum perFeature).congr fun xy =>
    (steinKernel_of_features F score xy.1 xy.2).symm
  exact ⟨total, finSum_nonneg fun r => sqNorm_nonneg (μ r)⟩

/-- Elementary polynomial-vs-exponential decay bound: for `u > 0`, `u³ · exp(-u) ≤ 27`. -/
@[trust_claim] theorem cube_mul_exp_neg_le {u : Carrier} (uPos : lt zero u) :
    le (mul (mul (mul u u) u) (exp (neg u))) (selection.ofRat 27) := by
  have threePos : lt zero (selection.ofRat 3) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 3).mpr (by decide +kernel)
  have thirdPos : lt zero (div u (selection.ofRat 3)) := div_positive uPos threePos
  have tang : le (div u (selection.ofRat 3)) (exp (div u (selection.ofRat 3))) := by
    have t := exp_tangent (div u (selection.ofRat 3))
    have h1 := one_positive
    real_grind
  have sq : le (mul (div u (selection.ofRat 3)) (div u (selection.ofRat 3)))
      (mul (exp (div u (selection.ofRat 3))) (exp (div u (selection.ofRat 3)))) :=
    le_trans (mul_le_mul_nonnegative_right tang (le_of_lt thirdPos))
      (mul_le_mul_nonnegative_left tang (le_of_lt (exp_positive _)))
  have cb : le (mul (mul (div u (selection.ofRat 3)) (div u (selection.ofRat 3)))
        (div u (selection.ofRat 3)))
      (mul (mul (exp (div u (selection.ofRat 3))) (exp (div u (selection.ofRat 3))))
        (exp (div u (selection.ofRat 3)))) :=
    le_trans (mul_le_mul_nonnegative_right sq (le_of_lt thirdPos))
      (mul_le_mul_nonnegative_left tang
        (mul_nonnegative (le_of_lt (exp_positive _)) (le_of_lt (exp_positive _))))
  have expCube : mul (mul (exp (div u (selection.ofRat 3))) (exp (div u (selection.ofRat 3))))
      (exp (div u (selection.ofRat 3))) = exp u := by
    rw [← exp_add, ← exp_add]
    congr 1
    have threeNe : selection.ofRat 3 ≠ zero := nonzero_of_positive threePos
    have sum3 : add (add (div u (selection.ofRat 3)) (div u (selection.ofRat 3)))
        (div u (selection.ofRat 3)) = mul (selection.ofRat 3) (div u (selection.ofRat 3)) := by
      have h3 : selection.ofRat 3 = add (add one one) one := by
        rw [← ofRat_one, ← ofRat_add, ← ofRat_add]
        exact congrArg selection.ofRat (by decide +kernel)
      rw [h3]; real_grind
    rw [sum3, mul_div_cancel _ threeNe]
  rw [expCube] at cb
  have scaled := mul_le_mul_nonnegative_right cb (le_of_lt (exp_positive (neg u)))
  rw [← exp_add, add_neg, exp_zero] at scaled
  have twentySeven : selection.ofRat 27 = mul (mul (selection.ofRat 3) (selection.ofRat 3)) (selection.ofRat 3) := by
    rw [← ofRat_mul, ← ofRat_mul]
    exact congrArg selection.ofRat (by decide +kernel)
  have threeNe : selection.ofRat 3 ≠ zero := nonzero_of_positive threePos
  have scaled27 := mul_le_mul_nonnegative_left scaled (le_of_lt (mul_positive (mul_positive threePos threePos) threePos))
  rw [mul_one, ← twentySeven] at scaled27
  have lhsEq : mul (selection.ofRat 27)
      (mul (mul (mul (div u (selection.ofRat 3)) (div u (selection.ofRat 3)))
        (div u (selection.ofRat 3))) (exp (neg u))) =
      mul (mul (mul u u) u) (exp (neg u)) := by
    rw [twentySeven]
    have hdiv : mul (selection.ofRat 3) (div u (selection.ofRat 3)) = u := mul_div_cancel _ threeNe
    calc
      mul (mul (mul (selection.ofRat 3) (selection.ofRat 3)) (selection.ofRat 3))
          (mul (mul (mul (div u (selection.ofRat 3)) (div u (selection.ofRat 3)))
            (div u (selection.ofRat 3))) (exp (neg u)))
          = mul (mul (mul (mul (selection.ofRat 3) (div u (selection.ofRat 3)))
              (mul (selection.ofRat 3) (div u (selection.ofRat 3))))
              (mul (selection.ofRat 3) (div u (selection.ofRat 3)))) (exp (neg u)) := by real_grind
      _ = mul (mul (mul u u) u) (exp (neg u)) := by rw [hdiv]
  rwa [lhsEq] at scaled27

/-- For `b > 0`, `x ↦ exp(-b x²)` integrates over `ℝ` to `√(π / b)`. -/
@[trust_claim] theorem gaussian_zeroth_moment {b : Carrier} (hb : lt zero b) :
    HasRealIntegral volume (fun x => exp (neg (mul b (mul x x))))
      (sqrt (NNReal.ofReal (div pi b))).val :=
  GaussianMoment.integral_curve hb

/-- For `b > 0`, `x ↦ x² · exp(-b x²)` integrates over `ℝ` to `(1 / (2 b)) √(π / b)`. -/
@[trust_claim] theorem gaussian_second_moment {b : Carrier} (hb : lt zero b) :
    HasRealIntegral volume (fun x => mul (mul x x) (exp (neg (mul b (mul x x)))))
      (mul (inverse (mul (selection.ofRat 2) b)) (sqrt (NNReal.ofReal (div pi b))).val) := by
  have second := GaussianMoment.integral hb 1
  rw [GaussianMoment.moment_one] at second
  exact second.congr fun x => by
    rw [GaussianMoment.integrand_succ, GaussianMoment.integrand_zero]
    rfl

/-- For `b > 0`, `x ↦ x · exp(-b x²)` integrates over `ℝ` to `0` (via 1D boundary-decay IBP). -/
@[trust_claim] theorem gaussian_first_moment {b : Carrier} (hb : lt zero b) :
    HasRealIntegral volume (fun x => mul x (exp (neg (mul b (mul x x))))) zero := by
  let h : Carrier → Carrier := fun x => exp (neg (mul b (mul x x)))
  let h' : Carrier → Carrier := fun x => mul (neg (mul (selection.ofRat 2) b)) (mul x (exp (neg (mul b (mul x x)))))
  have hDiff : ∀ x, HasDerivative h x (h' x) := fun x => by
    have sq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
    have inner := hasDerivative_neg (hasDerivative_smul b sq)
    have comp := hasDerivative_comp (hasDerivative_exp _) inner
    have eqVal : mul (exp (neg (mul b (mul x x)))) (neg (mul b (add (mul one x) (mul x one)))) = h' x := by
      unfold h'
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      rw [h2]; real_grind
    rwa [eqVal] at comp
  have h'Cont : ∀ x, Approaches (fun d => h' (add x d)) (h' x) := fun x =>
    approaches_mul (approaches_const _)
      (approaches_mul (hasDerivative_continuous (hasDerivative_identity x))
        (hasDerivative_continuous (hDiff x)))
  have h'Meas : MeasurableMap borel borel h' :=
    measurable_mul (MeasurableMap.constant borel borel _)
      (measurable_mul (MeasurableMap.identity borel)
        (MeasurableMap.comp exp_measurable (MeasurableMap.comp neg_measurable
          (measurable_mul (MeasurableMap.constant borel borel b)
            (measurable_mul (MeasurableMap.identity borel) (MeasurableMap.identity borel))))))
  have hSize : ENNReal.Finite (lintegral volume (fun x => ENNReal.ofReal (abs (h' x)))) := by
    have dom : ∀ x, le (abs (h' x))
        (mul (mul (selection.ofRat 2) b)
          (add (exp (neg (mul b (mul x x)))) (mul (mul x x) (exp (neg (mul b (mul x x))))))) := by
      intro x
      unfold h'
      rw [abs_mul, abs_neg, abs_of_nonnegative (le_of_lt (mul_positive ofRat_two_positive hb)),
        abs_mul, abs_of_nonnegative (le_of_lt (exp_positive _))]
      apply mul_le_mul_nonnegative_left _ (le_of_lt (mul_positive ofRat_two_positive hb))
      have rhsFact : add (exp (neg (mul b (mul x x)))) (mul (mul x x) (exp (neg (mul b (mul x x))))) =
          mul (add one (mul x x)) (exp (neg (mul b (mul x x)))) := by real_grind
      rw [rhsFact]
      apply mul_le_mul_nonnegative_right _ (le_of_lt (exp_positive _))
      have axLe : le (abs x) (add one (mul x x)) := by
        have sqGe : le zero (mul (sub (abs x) one) (sub (abs x) one)) := mul_self_nonnegative _
        have x2Eq : mul (abs x) (abs x) = mul x x := by
          rcases le_total zero x with h | h
          · rw [abs_of_nonnegative h]
          · rw [abs_of_nonpositive h, neg_mul_neg]
        have h0 := abs_nonnegative x
        have h1 := one_positive
        rw [← x2Eq]
        real_grind
      exact axLe
    have domInt := ((gaussian_zeroth_moment hb).add (gaussian_second_moment hb)).smul
      (mul (selection.ofRat 2) b)
    exact (hasRealIntegral_of_ae_dominated h'Meas (Measure.ae_of_forall dom) domInt).1
  have hZero := hasRealIntegral_volume_derivative_zero hDiff h'Cont h'Meas hSize
    (GaussianMoment.vanishes_curve hb)
  have cNe : neg (mul (selection.ofRat 2) b) ≠ zero := by
    intro h0
    have hp := mul_positive ofRat_two_positive hb
    real_grind
  have scaled := hZero.smul (inverse (neg (mul (selection.ofRat 2) b)))
  rw [mul_zero] at scaled
  exact scaled.congr fun x => by
    unfold h'
    rw [← mul_assoc, inverse_mul_cancel cNe, one_mul]

/-- For `b > 0`, `x ↦ x⁴ · exp(-b x²)` integrates over `ℝ` to `(3 / (4 b²)) √(π / b)`
(proved via 1D boundary-decay integration by parts on `x³ exp(-b x²)`). -/
@[trust_claim] theorem gaussian_fourth_moment {b : Carrier} (hb : lt zero b) :
    HasRealIntegral volume (fun x => mul (mul (mul x x) (mul x x)) (exp (neg (mul b (mul x x)))))
      (mul (div (selection.ofRat 3) (mul (selection.ofRat 4) (mul b b)))
        (sqrt (NNReal.ofReal (div pi b))).val) := by
  have fourth := GaussianMoment.integral hb 2
  rw [GaussianMoment.moment_two, ← inverse_mul_total,
    show mul (mul (selection.ofRat 2) b) (mul (selection.ofRat 2) b) =
      mul (selection.ofRat 4) (mul b b) by real_grind, ← div_eq_mul_inverse] at fourth
  exact fourth.congr fun x => by
    rw [GaussianMoment.integrand, GaussianMoment.even_two]
    rfl

/-- Derivative of `t ↦ sqNorm (subVector (updateCoord x i t) y)` at `x i` is `2 (x i - y i)`. -/
private theorem hasPartialDerivative_sqNorm_sub : {d : Nat} → (x y : Fin d → Carrier) → (i : Fin d) →
    HasPartialDerivative (fun z => sqNorm (subVector z y)) x i
      (mul (selection.ofRat 2) (sub (x i) (y i)))
  | 0, _, _, i => i.elim0
  | d + 1, x, y, i => by
      have split : ∀ z : Fin (d + 1) → Carrier,
          sqNorm (subVector z y) =
            add (sqNorm (subVector (fun j : Fin d => z j.castSucc) (fun j => y j.castSucc)))
              (mul (sub (z (Fin.last d)) (y (Fin.last d))) (sub (z (Fin.last d)) (y (Fin.last d)))) :=
        fun _ => rfl
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have constHead : ∀ t : Carrier,
            sqNorm (subVector (fun k : Fin d => updateCoord x (Fin.last d) t k.castSucc)
              (fun k => y k.castSucc)) =
            sqNorm (subVector (fun k : Fin d => x k.castSucc) (fun k => y k.castSucc)) := by
          intro t
          congr 1; funext k
          unfold subVector
          dsimp only
          rw [updateCoord_ne x (Fin.ne_of_lt (Fin.castSucc_lt_last k))]
        have eqF : (fun t => sqNorm (subVector (updateCoord x (Fin.last d) t) y)) =
            fun t => add (sqNorm (subVector (fun k : Fin d => x k.castSucc) (fun k => y k.castSucc)))
              (mul (sub t (y (Fin.last d))) (sub t (y (Fin.last d)))) := by
          funext t
          rw [split, constHead t, updateCoord_self]
        unfold HasPartialDerivative
        rw [eqF]
        have dSub := hasDerivative_sub (hasDerivative_identity (x (Fin.last d)))
          (hasDerivative_const (y (Fin.last d)) (x (Fin.last d)))
        have dSq := hasDerivative_mul dSub dSub
        have dAll := hasDerivative_add
          (hasDerivative_const (sqNorm (subVector (fun k : Fin d => x k.castSucc) (fun k => y k.castSucc))) (x (Fin.last d))) dSq
        have eqSlope : add zero (add (mul (sub one zero) (sub (x (Fin.last d)) (y (Fin.last d))))
            (mul (sub (x (Fin.last d)) (y (Fin.last d))) (sub one zero))) =
            mul (selection.ofRat 2) (sub (x (Fin.last d)) (y (Fin.last d))) := by
          have h2 : selection.ofRat 2 = add one one := by
            rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
          rw [h2]; real_grind
        rwa [eqSlope] at dAll
      · have ih := hasPartialDerivative_sqNorm_sub (fun k : Fin d => x k.castSucc)
          (fun k => y k.castSucc) j
        have eqF : (fun t => sqNorm (subVector (updateCoord x j.castSucc t) y)) =
            fun t => add
              (sqNorm (subVector (updateCoord (fun k : Fin d => x k.castSucc) j t) (fun k => y k.castSucc)))
              (mul (sub (x (Fin.last d)) (y (Fin.last d))) (sub (x (Fin.last d)) (y (Fin.last d)))) := by
          funext t
          rw [split, updateCoord_ne x (Fin.ne_of_gt (Fin.castSucc_lt_last j))]
          congr 2
          funext k
          unfold subVector updateCoord
          by_cases hkj : k = j
          · subst hkj; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hne : k.castSucc ≠ j.castSucc := fun eq => hkj (Fin.castSucc_inj.mp eq)
            simp only [ite_eq_right hne, ite_eq_right hkj]
        unfold HasPartialDerivative
        rw [eqF]
        have dAll := hasDerivative_add ih
          (hasDerivative_const (mul (sub (x (Fin.last d)) (y (Fin.last d))) (sub (x (Fin.last d)) (y (Fin.last d))))
            (x j.castSucc))
        rwa [add_zero] at dAll

/-- Precision-parameterized RBF kernel `k_a(x, y) = exp(-a ‖x - y‖² / 2)` for `a > 0`.
Recovers bandwidth-`σ` RBF at `a = 1 / σ²` and the IMQ Gaussian mixture slice at `a = 2 t²`. -/
@[expose] noncomputable def rbfKernelPrec (d : Nat) (a : Carrier) : DiffKernel d where
  k x y := exp (neg (mul (half a) (sqNorm (subVector x y))))
  gradX x y i := mul (neg (mul a (sub (x i) (y i))))
    (exp (neg (mul (half a) (sqNorm (subVector x y)))))
  gradY x y i := mul (mul a (sub (x i) (y i)))
    (exp (neg (mul (half a) (sqNorm (subVector x y)))))
  mixedDiag x y i := mul (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))
    (exp (neg (mul (half a) (sqNorm (subVector x y)))))
  symm x y := by
    congr 3
    have sqSymm : ∀ {n : Nat} (u v : Fin n → Carrier),
        sqNorm (subVector u v) = sqNorm (subVector v u) := by
      intro n u v
      induction n with
      | zero => rfl
      | succ m ih =>
          show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
              (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
            add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
              (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
          rw [ih]
          congr 1; real_grind
    exact sqSymm x y
  gradX_spec x y i := by
    have dSq := hasPartialDerivative_sqNorm_sub x y i
    have dInner := hasDerivative_neg (hasDerivative_smul (half a) dSq)
    have dExp := hasDerivative_comp (hasDerivative_exp _) dInner
    have eqS : mul (exp (neg (mul (half a) (sqNorm (subVector x y)))))
        (neg (mul (half a) (mul (selection.ofRat 2) (sub (x i) (y i))))) =
        mul (neg (mul a (sub (x i) (y i)))) (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have hh := add_half a
      rw [h2]; real_grind
    rwa [updateCoord_id, eqS] at dExp
  gradY_spec x y i := by
    have sqSymm : ∀ z : Fin d → Carrier, sqNorm (subVector x z) = sqNorm (subVector z x) := by
      intro z
      have h : ∀ {n : Nat} (u v : Fin n → Carrier),
          sqNorm (subVector u v) = sqNorm (subVector v u) := by
        intro n u v
        induction n with
        | zero => rfl
        | succ m ih =>
            show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
                (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
              add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
                (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
            rw [ih]; congr 1; real_grind
      exact h x z
    have eqF : (fun t => exp (neg (mul (half a) (sqNorm (subVector x (updateCoord y i t)))))) =
        fun t => exp (neg (mul (half a) (sqNorm (subVector (updateCoord y i t) x)))) :=
      funext fun t => by rw [sqSymm]
    unfold HasPartialDerivative
    rw [eqF]
    have dSq := hasPartialDerivative_sqNorm_sub y x i
    have dInner := hasDerivative_neg (hasDerivative_smul (half a) dSq)
    have dExp := hasDerivative_comp (hasDerivative_exp _) dInner
    have eqS : mul (exp (neg (mul (half a) (sqNorm (subVector y x)))))
        (neg (mul (half a) (mul (selection.ofRat 2) (sub (y i) (x i))))) =
        mul (mul a (sub (x i) (y i))) (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
      rw [sqSymm y]
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have hh := add_half a
      rw [h2]; real_grind
    rwa [updateCoord_id, eqS] at dExp
  mixedDiag_spec_x x y i := by
    have dLin := hasDerivative_smul a (hasDerivative_sub (hasDerivative_identity (x i))
      (hasDerivative_const (y i) (x i)))
    have dK : HasDerivative (fun t => exp (neg (mul (half a) (sqNorm (subVector (updateCoord x i t) y))))) (x i)
        (mul (neg (mul a (sub (x i) (y i)))) (exp (neg (mul (half a) (sqNorm (subVector x y)))))) := by
      have dSq := hasPartialDerivative_sqNorm_sub x y i
      have dInner := hasDerivative_neg (hasDerivative_smul (half a) dSq)
      have dExp := hasDerivative_comp (hasDerivative_exp _) dInner
      have eqS : mul (exp (neg (mul (half a) (sqNorm (subVector x y)))))
          (neg (mul (half a) (mul (selection.ofRat 2) (sub (x i) (y i))))) =
          mul (neg (mul a (sub (x i) (y i)))) (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
        have h2 : selection.ofRat 2 = add one one := by
          rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
        have hh := add_half a
        rw [h2]; real_grind
      rwa [updateCoord_id, eqS] at dExp
    have prod := hasDerivative_mul dLin dK
    have eqF : (fun t => mul (mul a (sub (updateCoord x i t i) (y i)))
          (exp (neg (mul (half a) (sqNorm (subVector (updateCoord x i t) y)))))) =
        fun t => mul (mul a (sub t (y i)))
          (exp (neg (mul (half a) (sqNorm (subVector (updateCoord x i t) y))))) :=
      funext fun t => by rw [updateCoord_self]
    unfold HasPartialDerivative
    rw [eqF]
    rw [updateCoord_id] at prod
    have eqS : add (mul (mul a (sub one zero)) (exp (neg (mul (half a) (sqNorm (subVector x y))))))
        (mul (mul a (sub (x i) (y i)))
          (mul (neg (mul a (sub (x i) (y i)))) (exp (neg (mul (half a) (sqNorm (subVector x y))))))) =
        mul (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))
          (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
      real_grind
    rwa [eqS] at prod
  mixedDiag_spec_y x y i := by
    have dLin := hasDerivative_neg (hasDerivative_smul a (hasDerivative_sub
      (hasDerivative_const (x i) (y i)) (hasDerivative_identity (y i))))
    have sqSymm : ∀ z : Fin d → Carrier, sqNorm (subVector x z) = sqNorm (subVector z x) := by
      intro z
      have h : ∀ {n : Nat} (u v : Fin n → Carrier),
          sqNorm (subVector u v) = sqNorm (subVector v u) := by
        intro n u v
        induction n with
        | zero => rfl
        | succ m ih =>
            show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
                (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
              add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
                (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
            rw [ih]; congr 1; real_grind
      exact h x z
    have dK : HasDerivative (fun t => exp (neg (mul (half a) (sqNorm (subVector x (updateCoord y i t)))))) (y i)
        (mul (mul a (sub (x i) (y i))) (exp (neg (mul (half a) (sqNorm (subVector x y)))))) := by
      have eqG : (fun t => exp (neg (mul (half a) (sqNorm (subVector x (updateCoord y i t)))))) =
          fun t => exp (neg (mul (half a) (sqNorm (subVector (updateCoord y i t) x)))) :=
        funext fun t => by rw [sqSymm]
      rw [eqG]
      have dSq := hasPartialDerivative_sqNorm_sub y x i
      have dInner := hasDerivative_neg (hasDerivative_smul (half a) dSq)
      have dExp := hasDerivative_comp (hasDerivative_exp _) dInner
      have eqS : mul (exp (neg (mul (half a) (sqNorm (subVector y x)))))
          (neg (mul (half a) (mul (selection.ofRat 2) (sub (y i) (x i))))) =
          mul (mul a (sub (x i) (y i))) (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
        rw [sqSymm y]
        have h2 : selection.ofRat 2 = add one one := by
          rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
        have hh := add_half a
        rw [h2]; real_grind
      rwa [updateCoord_id, eqS] at dExp
    have prod := hasDerivative_mul dLin dK
    have eqF : (fun t => mul (neg (mul a (sub (x i) (updateCoord y i t i))))
          (exp (neg (mul (half a) (sqNorm (subVector x (updateCoord y i t))))))) =
        fun t => mul (neg (mul a (sub (x i) t)))
          (exp (neg (mul (half a) (sqNorm (subVector x (updateCoord y i t)))))) :=
      funext fun t => by rw [updateCoord_self]
    unfold HasPartialDerivative
    rw [eqF]
    rw [updateCoord_id] at prod
    have eqS : add (mul (neg (mul a (sub zero one))) (exp (neg (mul (half a) (sqNorm (subVector x y))))))
        (mul (neg (mul a (sub (x i) (y i))))
          (mul (mul a (sub (x i) (y i))) (exp (neg (mul (half a) (sqNorm (subVector x y))))))) =
        mul (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))
          (exp (neg (mul (half a) (sqNorm (subVector x y))))) := by
      real_grind
    rwa [eqS] at prod

/-- Standard RBF kernel `k_σ(x, y) = exp(-‖x - y‖² / (2 σ²))` with bandwidth `σ > 0`. -/
@[expose] noncomputable def rbfKernel (d : Nat) (sigma : Carrier) : DiffKernel d :=
  rbfKernelPrec d (inverse (mul sigma sigma))

/-- Gaussian-convolution feature `φ_a(w, x) = exp(-a ‖x - w‖²)`. -/
@[expose] noncomputable def rbfFeature {d : Nat} (a : Carrier) (w x : Fin d → Carrier) : Carrier :=
  exp (neg (mul a (sqNorm (subVector x w))))

/-- Stein-transformed Gaussian-convolution feature for `rbfKernelPrec d a`. -/
@[expose] noncomputable def rbfSteinFeature {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) (a : Carrier)
    (w x : Fin d → Carrier) (i : Fin d) : Carrier :=
  mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) (w i)))) (rbfFeature a w x)

/-- Normalization factor `Z_a = √(π / (2 a))` of the 1D Gaussian convolution. -/
@[expose] noncomputable def rbfConvNorm (a : Carrier) : Carrier :=
  (sqrt (NNReal.ofReal (div pi (mul (selection.ofRat 2) a)))).val

/-- Recursive `d`-th power of a real scalar. -/
@[expose] noncomputable def powNat (c : Carrier) : Nat → Carrier
  | 0 => one
  | d + 1 => mul c (powNat c d)

private theorem powNat_pos {c : Carrier} (hc : lt zero c) : (d : Nat) → lt zero (powNat c d)
  | 0 => one_positive
  | d + 1 => mul_positive hc (powNat_pos hc d)

private theorem hasRealIntegral_volume_translate {f : Carrier → Carrier} {v : Carrier}
    (shift : Carrier) (hf : HasRealIntegral volume f v) :
    HasRealIntegral volume (fun t => f (add shift t)) v := by
  have hMap := map_volume_translate shift
  rw [← hMap] at hf
  exact hasRealIntegral_of_map volume (fun t => add shift t) (translate_measurable shift) hf

/-- 1D Gaussian convolution building blocks at precision `a > 0`. -/
@[trust_claim] theorem rbf_conv_1d_blocks {a : Carrier} (ha : lt zero a) (x y sx sy : Carrier) :
    let k1 := exp (neg (mul (half a) (mul (sub x y) (sub x y))))
    let Z := rbfConvNorm a
    HasRealIntegral volume (fun w => mul (exp (neg (mul a (mul (sub x w) (sub x w)))))
        (exp (neg (mul a (mul (sub y w) (sub y w)))))) (mul Z k1) ∧
    HasRealIntegral volume (fun w =>
        mul (mul (sub sx (mul (mul (selection.ofRat 2) a) (sub x w)))
          (exp (neg (mul a (mul (sub x w) (sub x w))))))
        (mul (sub sy (mul (mul (selection.ofRat 2) a) (sub y w)))
          (exp (neg (mul a (mul (sub y w) (sub y w)))))))
      (mul Z (mul (add (add (mul sx sy) (mul sx (mul a (sub x y))))
        (add (mul (neg (mul a (sub x y))) sy)
          (sub a (mul (mul a a) (mul (sub x y) (sub x y)))))) k1)) := by
  intro k1 Z
  let b := mul (selection.ofRat 2) a
  have hb : lt zero b := mul_positive ofRat_two_positive ha
  let m := half (add x y)
  let δ := half (sub x y)
  have hhXY := add_half (add x y)
  have hhSub := add_half (sub x y)
  have hhA := add_half a
  have h2 : selection.ofRat 2 = add one one := by
    rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have expProd : ∀ u : Carrier,
      mul (exp (neg (mul a (mul (sub x (add m u)) (sub x (add m u))))))
        (exp (neg (mul a (mul (sub y (add m u)) (sub y (add m u)))))) =
      mul k1 (exp (neg (mul b (mul u u)))) := by
    intro u
    rw [← exp_add, ← exp_add]
    congr 1
    show add (neg (mul a (mul (sub x (add m u)) (sub x (add m u)))))
        (neg (mul a (mul (sub y (add m u)) (sub y (add m u))))) =
      add (neg (mul (half a) (mul (sub x y) (sub x y)))) (neg (mul b (mul u u)))
    have xm : sub x m = δ := by dsimp only [m, δ]; real_grind
    have ym : sub y m = neg δ := by dsimp only [m, δ]; real_grind
    have subX : sub x (add m u) = sub δ u := by dsimp only [m, δ]; real_grind
    have subY : sub y (add m u) = sub (neg δ) u := by dsimp only [m, δ]; real_grind
    rw [subX, subY]
    show _ = add (neg (mul (half a) (mul (sub x y) (sub x y)))) (neg (mul (mul (selection.ofRat 2) a) (mul u u)))
    rw [h2]
    real_grind
  have int0_u : HasRealIntegral volume (fun u => mul k1 (exp (neg (mul b (mul u u))))) (mul Z k1) := by
    have h := (gaussian_zeroth_moment hb).smul k1
    rw [mul_comm k1] at h
    exact h
  have int0 : HasRealIntegral volume (fun w => mul (exp (neg (mul a (mul (sub x w) (sub x w)))))
      (exp (neg (mul a (mul (sub y w) (sub y w)))))) (mul Z k1) := by
    have shifted := hasRealIntegral_volume_translate (neg m) (int0_u.congr fun u => (expProd u).symm)
    exact shifted.congr fun w => by
      have eqW : add m (add (neg m) w) = w := by real_grind
      rw [eqW]
  refine ⟨int0, ?_⟩
  let A := sub sx (mul a (sub x y))
  let B := add sy (mul a (sub x y))
  have factor_u : ∀ u : Carrier,
      mul (mul (sub sx (mul b (sub x (add m u)))) (exp (neg (mul a (mul (sub x (add m u)) (sub x (add m u)))))))
        (mul (sub sy (mul b (sub y (add m u)))) (exp (neg (mul a (mul (sub y (add m u)) (sub y (add m u))))))) =
      add (add (mul (mul A B) (mul k1 (exp (neg (mul b (mul u u))))))
               (mul (mul (mul b (add A B)) k1) (mul u (exp (neg (mul b (mul u u)))))))
          (mul (mul (mul b b) k1) (mul (mul u u) (exp (neg (mul b (mul u u)))))) := by
    intro u
    have eP := expProd u
    have hX : sub sx (mul b (sub x (add m u))) = add A (mul b u) := by
      show sub sx (mul (mul (selection.ofRat 2) a) (sub x (add (half (add x y)) u))) =
        add (sub sx (mul a (sub x y))) (mul (mul (selection.ofRat 2) a) u)
      rw [h2]; real_grind
    have hY : sub sy (mul b (sub y (add m u))) = add B (mul b u) := by
      show sub sy (mul (mul (selection.ofRat 2) a) (sub y (add (half (add x y)) u))) =
        add (add sy (mul a (sub x y))) (mul (mul (selection.ofRat 2) a) u)
      rw [h2]; real_grind
    rw [hX, hY]
    calc
      mul (mul (add A (mul b u)) (exp (neg (mul a (mul (sub x (add m u)) (sub x (add m u)))))))
          (mul (add B (mul b u)) (exp (neg (mul a (mul (sub y (add m u)) (sub y (add m u)))))))
          = mul (mul (add A (mul b u)) (add B (mul b u)))
              (mul (exp (neg (mul a (mul (sub x (add m u)) (sub x (add m u))))))
                (exp (neg (mul a (mul (sub y (add m u)) (sub y (add m u))))))) := by real_grind
      _ = mul (mul (add A (mul b u)) (add B (mul b u))) (mul k1 (exp (neg (mul b (mul u u))))) := by
            rw [eP]
      _ = _ := by real_grind
  have intU := ((int0_u.smul (mul A B)).add
      ((gaussian_first_moment hb).smul (mul (mul b (add A B)) k1))).add
      ((gaussian_second_moment hb).smul (mul (mul b b) k1))
  have valEq : add (add (mul (mul A B) (mul Z k1)) (mul (mul (mul b (add A B)) k1) zero))
      (mul (mul (mul b b) k1) (mul (inverse (mul (selection.ofRat 2) b)) Z)) =
      mul Z (mul (add (add (mul sx sy) (mul sx (mul a (sub x y))))
        (add (mul (neg (mul a (sub x y))) sy)
          (sub a (mul (mul a a) (mul (sub x y) (sub x y)))))) k1) := by
    have twoBNe : mul (selection.ofRat 2) b ≠ zero := nonzero_of_positive (mul_positive ofRat_two_positive hb)
    have bSqCancel : mul (mul b b) (inverse (mul (selection.ofRat 2) b)) = a := by
      apply mul_right_cancel_of_nonzero twoBNe
      rw [mul_assoc, inverse_mul_cancel twoBNe, mul_one]
      show mul (mul (selection.ofRat 2) a) (mul (selection.ofRat 2) a) =
        mul a (mul (selection.ofRat 2) (mul (selection.ofRat 2) a))
      real_grind
    have term3 : mul (mul (mul b b) k1) (mul (inverse (mul (selection.ofRat 2) b)) Z) =
        mul Z (mul a k1) := by
      calc
        mul (mul (mul b b) k1) (mul (inverse (mul (selection.ofRat 2) b)) Z)
            = mul Z (mul (mul (mul b b) (inverse (mul (selection.ofRat 2) b))) k1) := by real_grind
        _ = mul Z (mul a k1) := by rw [bSqCancel]
    rw [mul_zero, add_zero, term3]
    show add (mul (mul (sub sx (mul a (sub x y))) (add sy (mul a (sub x y)))) (mul Z k1))
        (mul Z (mul a k1)) = _
    real_grind
  have eqZ : (sqrt (NNReal.ofReal (div pi b))).val = Z := rfl
  rw [eqZ, valEq] at intU
  have shifted := hasRealIntegral_volume_translate (neg m) (intU.congr fun u => (factor_u u).symm)
  exact shifted.congr fun w => by
    have eqW : add m (add (neg m) w) = w := by real_grind
    rw [eqW]

/-- Multivariate Gaussian-convolution integral of `φ_a(w, x) φ_a(w, y)`. -/
private theorem rbf_conv_k_integral {a : Carrier} (ha : lt zero a) :
    {d : Nat} → (x y : Fin d → Carrier) →
    HasRealIntegral (volumePi d) (fun w => mul (rbfFeature a w x) (rbfFeature a w y))
      (mul (powNat (rbfConvNorm a) d) ((rbfKernelPrec d a).k x y))
  | 0, x, y => by
      rw [volumePi_zero]
      have hVal : mul (powNat (rbfConvNorm a) 0) ((rbfKernelPrec 0 a).k x y) = one := by
        show mul one (exp (neg (mul (half a) zero))) = one
        rw [mul_zero, neg_zero, exp_zero, mul_one]
      rw [hVal]
      have eqOne : (fun w : Fin 0 → Carrier => mul (rbfFeature a w x) (rbfFeature a w y)) = fun _ => one := by
        funext w
        unfold rbfFeature sqNorm
        show mul (exp (neg (mul a zero))) (exp (neg (mul a zero))) = one
        rw [mul_zero, neg_zero, exp_zero, mul_one]
      rw [eqOne]
      exact HasRealIntegral.const (Measure.IsProbability.dirac _ _) one
  | d + 1, x, y => by
      let x0 := x 0
      let y0 := y 0
      let xRest : Fin d → Carrier := fun j => x j.succ
      let yRest : Fin d → Carrier := fun j => y j.succ
      have ih := rbf_conv_k_integral ha xRest yRest
      have h0 := (rbf_conv_1d_blocks ha x0 y0 zero zero).1
      have factorW : ∀ pair : Carrier × (Fin d → Carrier),
          mul (rbfFeature a (finCons d pair) x) (rbfFeature a (finCons d pair) y) =
            mul (mul (exp (neg (mul a (mul (sub x0 pair.1) (sub x0 pair.1)))))
                (exp (neg (mul a (mul (sub y0 pair.1) (sub y0 pair.1))))))
              (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest)) := by
        intro ⟨w0, wRest⟩
        have sqSplit : ∀ z : Fin (d + 1) → Carrier,
            sqNorm (subVector z (finCons d (w0, wRest))) =
              add (mul (sub (z 0) w0) (sub (z 0) w0))
                (sqNorm (subVector (fun j : Fin d => z j.succ) wRest)) := by
          intro z
          have hfin : ∀ {k : Nat} (v : Fin (k + 1) → Carrier),
              finSum v = add (v 0) (finSum (fun j : Fin k => v j.succ)) := by
            intro k v
            induction k with
            | zero =>
                show add zero (v 0) = add (v 0) zero
                rw [zero_add, add_zero]
            | succ k' ihk =>
                show add (finSum (fun j : Fin (k' + 1) => v j.castSucc)) (v (Fin.last (k' + 1))) =
                  add (v 0) (add (finSum (fun j : Fin k' => v j.succ.castSucc)) (v (Fin.last (k' + 1))))
                rw [ihk (fun j => v j.castSucc), add_assoc]
                rfl
          unfold sqNorm
          rw [dotVector_eq_finSum, dotVector_eq_finSum, hfin]
          rfl
        unfold rbfFeature
        have negAdd : ∀ u v : Carrier, neg (add u v) = add (neg u) (neg v) := fun _ _ => by real_grind
        rw [sqSplit x, sqSplit y, mul_add, mul_add, negAdd, negAdd, exp_add, exp_add]
        real_grind
      have kSplit : (rbfKernelPrec (d + 1) a).k x y =
          mul (exp (neg (mul (half a) (mul (sub x0 y0) (sub x0 y0)))))
            ((rbfKernelPrec d a).k xRest yRest) := by
        have sqSplit : sqNorm (subVector x y) =
            add (mul (sub x0 y0) (sub x0 y0)) (sqNorm (subVector xRest yRest)) := by
          have hfin : ∀ {k : Nat} (v : Fin (k + 1) → Carrier),
              finSum v = add (v 0) (finSum (fun j : Fin k => v j.succ)) := by
            intro k v
            induction k with
            | zero => show add zero (v 0) = add (v 0) zero; rw [zero_add, add_zero]
            | succ k' ihk =>
                show add (finSum (fun j : Fin (k' + 1) => v j.castSucc)) (v (Fin.last (k' + 1))) =
                  add (v 0) (add (finSum (fun j : Fin k' => v j.succ.castSucc)) (v (Fin.last (k' + 1))))
                rw [ihk (fun j => v j.castSucc), add_assoc]
                rfl
          unfold sqNorm
          rw [dotVector_eq_finSum, dotVector_eq_finSum, hfin]
          rfl
        show exp (neg (mul (half a) (sqNorm (subVector x y)))) =
          mul (exp (neg (mul (half a) (mul (sub x0 y0) (sub x0 y0)))))
            (exp (neg (mul (half a) (sqNorm (subVector xRest yRest)))))
        have negAdd : ∀ u v : Carrier, neg (add u v) = add (neg u) (neg v) := fun _ _ => by real_grind
        rw [sqSplit, mul_add, negAdd, exp_add]
      have prodInt : HasRealIntegral (Measure.prod volume (volumePi d) (volumePiSFinite d))
          (fun pair => mul (rbfFeature a (finCons d pair) x) (rbfFeature a (finCons d pair) y))
          (mul (mul (rbfConvNorm a) (exp (neg (mul (half a) (mul (sub x0 y0) (sub x0 y0))))))
            (mul (powNat (rbfConvNorm a) d) ((rbfKernelPrec d a).k xRest yRest))) := by
        have mLeft : MeasurableMap borel borel
            (fun w => mul (exp (neg (mul a (mul (sub x0 w) (sub x0 w)))))
              (exp (neg (mul a (mul (sub y0 w) (sub y0 w)))))) := h0.measurable
        have mRight : MeasurableMap (Space.pi fun _ : Fin d => borel) borel
            (fun w => mul (rbfFeature a w xRest) (rbfFeature a w yRest)) := ih.measurable
        have mProd : MeasurableMap (Space.product borel (Space.pi fun _ : Fin d => borel)) borel
            (fun pair => mul (mul (exp (neg (mul a (mul (sub x0 pair.1) (sub x0 pair.1)))))
                (exp (neg (mul a (mul (sub y0 pair.1) (sub y0 pair.1))))))
              (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest))) :=
          fun {set} hset => measurable_mul (MeasurableMap.comp mLeft (Space.first_measurable _ _))
            (MeasurableMap.comp mRight (Space.second_measurable _ _)) hset
        have sL := Exists.elim h0 fun p _ => p.lintegral_abs_finite
        have sR := Exists.elim ih fun p _ => p.lintegral_abs_finite
        have pSize : ENNReal.Finite (lintegral (Measure.prod volume (volumePi d) (volumePiSFinite d))
            (fun pair => ENNReal.ofReal (abs (mul (mul (exp (neg (mul a (mul (sub x0 pair.1) (sub x0 pair.1)))))
                (exp (neg (mul a (mul (sub y0 pair.1) (sub y0 pair.1))))))
              (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest)))))) := by
          rw [lintegral_prod volume (volumePi d) (volumePiSFinite d) (abs_measurable mProd)]
          have innerEq : (fun w0 => lintegral (volumePi d) (fun wRest =>
                ENNReal.ofReal (abs (mul (mul (exp (neg (mul a (mul (sub x0 w0) (sub x0 w0)))))
                    (exp (neg (mul a (mul (sub y0 w0) (sub y0 w0))))))
                  (mul (rbfFeature a wRest xRest) (rbfFeature a wRest yRest)))))) =
              fun w0 => ENNReal.mul
                (lintegral (volumePi d) (fun wRest => ENNReal.ofReal (abs (mul (rbfFeature a wRest xRest)
                  (rbfFeature a wRest yRest)))))
                (ENNReal.ofReal (abs (mul (exp (neg (mul a (mul (sub x0 w0) (sub x0 w0)))))
                  (exp (neg (mul a (mul (sub y0 w0) (sub y0 w0)))))))) := by
            funext w0
            have eqM : (fun wRest => ENNReal.ofReal (abs (mul (mul (exp (neg (mul a (mul (sub x0 w0) (sub x0 w0)))))
                    (exp (neg (mul a (mul (sub y0 w0) (sub y0 w0))))))
                  (mul (rbfFeature a wRest xRest) (rbfFeature a wRest yRest))))) =
                fun wRest => ENNReal.mul
                  (ENNReal.ofReal (abs (mul (exp (neg (mul a (mul (sub x0 w0) (sub x0 w0)))))
                    (exp (neg (mul a (mul (sub y0 w0) (sub y0 w0))))))))
                  (ENNReal.ofReal (abs (mul (rbfFeature a wRest xRest) (rbfFeature a wRest yRest)))) := by
              funext wRest; rw [abs_mul, ofReal_mul (abs_nonnegative _) (abs_nonnegative _)]
            rw [eqM, lintegral_smul _ _ (abs_measurable mRight), ENNReal.mul_comm]
          rw [innerEq, lintegral_smul _ _ (abs_measurable mLeft)]
          exact ENNReal.mul_finite sR sL
        have hFub := hasRealIntegral_prod volume (volumePi d) (volumePiSFinite d) mProd pSize
          (Measure.ae_of_forall fun w0 => ih.smul
            (mul (exp (neg (mul a (mul (sub x0 w0) (sub x0 w0)))))
              (exp (neg (mul a (mul (sub y0 w0) (sub y0 w0)))))))
          ((h0.smul _).congr fun w0 => mul_comm _ _)
        rw [mul_comm (mul (powNat (rbfConvNorm a) d) _)] at hFub
        exact hFub.congr fun pair => (factorW pair).symm
      have eqVal : mul (mul (rbfConvNorm a) (exp (neg (mul (half a) (mul (sub x0 y0) (sub x0 y0))))))
            (mul (powNat (rbfConvNorm a) d) ((rbfKernelPrec d a).k xRest yRest)) =
          mul (powNat (rbfConvNorm a) (d + 1)) ((rbfKernelPrec (d + 1) a).k x y) := by
        rw [kSplit]; show _ = mul (mul (rbfConvNorm a) (powNat (rbfConvNorm a) d)) _; real_grind
      rw [eqVal] at prodInt
      rw [volumePi_succ d]
      have targetMeas : MeasurableMap (Space.pi fun _ : Fin (d + 1) => borel) borel
          (fun w => mul (rbfFeature a w x) (rbfFeature a w y)) := by
        have featMeas : ∀ z : Fin (d + 1) → Carrier,
            MeasurableMap (Space.pi fun _ : Fin (d + 1) => borel) borel (fun w => rbfFeature a w z) := fun z => by
          have eqS : (fun w => rbfFeature a w z) =
              fun w => exp (neg (mul a (finSum (fun i => mul (sub (z i) (w i)) (sub (z i) (w i)))))) :=
            funext fun w => by unfold rbfFeature sqNorm; rw [dotVector_eq_finSum]; rfl
          rw [eqS]
          have termMeas : ∀ i : Fin (d + 1),
              MeasurableMap (Space.pi fun _ : Fin (d + 1) => borel) borel
                (fun w => mul (sub (z i) (w i)) (sub (z i) (w i))) := fun i =>
            measurable_mul
              (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (d + 1) => borel) borel (z i))
                (Space.coordinate_measurable (fun _ : Fin (d + 1) => borel) i))
              (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (d + 1) => borel) borel (z i))
                (Space.coordinate_measurable (fun _ : Fin (d + 1) => borel) i))
          exact fun {set} hset => MeasurableMap.comp exp_measurable (MeasurableMap.comp neg_measurable
            (measurable_mul (MeasurableMap.constant (Space.pi fun _ : Fin (d + 1) => borel) borel a)
              (measurable_finSum termMeas))) hset
        exact fun {set} hset => measurable_mul (featMeas x) (featMeas y) hset
      exact hasRealIntegral_map _ (finCons d) (finCons_measurable d) targetMeas prodInt

/-- Exact Gaussian-convolution integral feature representation of the RBF Stein
kernel for any `a > 0`:
`u_p^{RBF(a)}(x, y) = Z_a^(-d) ∫_{ℝ^d} ⟨g_a(w, x), g_a(w, y)⟩ dw`. -/
@[trust_claim] theorem rbf_steinKernel_integral_rep {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) {a : Carrier} (ha : lt zero a)
    (x y : Fin d → Carrier) :
    HasRealIntegral (volumePi d)
      (fun w => FiniteVector.dotVector
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a w x i))
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a w y i)))
      (steinKernel score (rbfKernelPrec d a) x y) := by
  have ZPos : lt zero (rbfConvNorm a) :=
    sqrt_positive (NNReal.ofReal (div pi (mul (selection.ofRat 2) a))) (by
      change lt zero (NNReal.toReal (NNReal.ofReal _))
      have hp := div_positive pi_positive (mul_positive ofRat_two_positive ha)
      rw [NNReal.toReal_ofReal hp.1]; exact hp)
  have ZPowPos : lt zero (powNat (rbfConvNorm a) d) := powNat_pos ZPos d
  have invSqEq : mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
      (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val) =
      inverse (powNat (rbfConvNorm a) d) := by
    have rPos : lt zero (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val :=
      sqrt_positive _ (by
        change lt zero (NNReal.toReal (NNReal.ofReal _))
        rw [NNReal.toReal_ofReal ZPowPos.1]; exact ZPowPos)
    have rSq : mul (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val
        (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val = powNat (rbfConvNorm a) d := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal (powNat (rbfConvNorm a) d)))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal ZPowPos.1] at h
      exact h
    rw [← inverse_mul (nonzero_of_positive rPos) (nonzero_of_positive rPos), rSq]
  have coordInt : ∀ i : Fin d, HasRealIntegral (volumePi d)
      (fun w => mul (rbfSteinFeature score a w x i) (rbfSteinFeature score a w y i))
      (mul (powNat (rbfConvNorm a) d)
        (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
          (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
            (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
          ((rbfKernelPrec d a).k x y))) := by
    cases d with
    | zero => intro i; exact i.elim0
    | succ m =>
        intro i
        let xRest : Fin m → Carrier := fun pos => x (Kernel.laneSkip i pos)
        let yRest : Fin m → Carrier := fun pos => y (Kernel.laneSkip i pos)
        have hRest := rbf_conv_k_integral ha xRest yRest
        have hI := (rbf_conv_1d_blocks ha (x i) (y i) (score x i) (score y i)).2
        have sqLane : ∀ (z : Fin (m + 1) → Carrier) (pair : Carrier × (Fin m → Carrier)),
            sqNorm (subVector z (Kernel.laneInsert i pair)) =
              add (mul (sub (z i) pair.1) (sub (z i) pair.1))
                (sqNorm (subVector (fun pos : Fin m => z (Kernel.laneSkip i pos)) pair.2)) := by
          intro z pair
          have sumSplit : ∀ (f : Fin (m + 1) → Carrier),
              finSum f = add (f i) (finSum (fun pos : Fin m => f (Kernel.laneSkip i pos))) := by
            intro f
            have eqList : ∀ {k : Nat} (v : Fin k → Carrier),
                finSum v = additiveLaws.listSum ((List.finRange k).map v) := by
              intro k v
              induction k with
              | zero => rfl
              | succ k' ih =>
                  have hS : List.finRange (k' + 1) = (List.finRange k').map Fin.castSucc ++ [Fin.last k'] := by
                    apply List.ext_getElem
                    · simp
                    · intro idx h1 _
                      simp only [List.getElem_finRange]
                      by_cases hlt : idx < k'
                      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; rfl
                      · have heq : idx = k' := by simp at h1; omega
                        subst heq; rw [List.getElem_append_right (by simp)]
                        simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
                        exact Fin.ext rfl
                  rw [hS, List.map_append, List.map_map, listSum_append]
                  show add (finSum (fun j : Fin k' => v j.castSucc)) (v (Fin.last k')) =
                    add (additiveLaws.listSum ((List.finRange k').map fun j => v j.castSucc)) (add (v (Fin.last k')) zero)
                  rw [ih, add_zero]
            have filterSkip : (List.finRange (m + 1)).filter (fun j => decide (j ≠ i)) =
                (List.finRange m).map (Kernel.laneSkip i) := by
              have hLeft : (List.finRange (m + 1)).filter (fun j => decide (j ≠ i)) =
                  ((List.finRange (m + 1)).take i.val) ++ ((List.finRange (m + 1)).drop (i.val + 1)) := by
                have hsplit : List.finRange (m + 1) =
                    (List.finRange (m + 1)).take i.val ++ i :: (List.finRange (m + 1)).drop (i.val + 1) := by
                  have h := List.take_append_drop i.val (List.finRange (m + 1))
                  have hdrop : (List.finRange (m + 1)).drop i.val =
                      i :: (List.finRange (m + 1)).drop (i.val + 1) := by
                    rw [List.drop_eq_getElem_cons (by simp [i.isLt])]
                    simp
                  rw [hdrop] at h
                  exact h.symm
                conv => lhs; rw [hsplit]
                rw [List.filter_append, List.filter_cons,
                  show decide (i ≠ i) = false by simp]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hTake : ((List.finRange (m + 1)).take i.val).filter (fun j => decide (j ≠ i)) =
                    (List.finRange (m + 1)).take i.val := by
                  apply List.filter_eq_self.mpr
                  intro j hj
                  have hlt : j.val < i.val := by
                    rcases List.mem_iff_getElem.mp hj with ⟨k, hk, rfl⟩
                    simp only [List.length_take, List.length_finRange] at hk
                    rw [List.getElem_take, List.getElem_finRange]
                    show k < i.val
                    omega
                  exact decide_eq_true (fun eq => by subst eq; omega)
                have hDrop : ((List.finRange (m + 1)).drop (i.val + 1)).filter (fun j => decide (j ≠ i)) =
                    (List.finRange (m + 1)).drop (i.val + 1) := by
                  apply List.filter_eq_self.mpr
                  intro j hj
                  have hgt : i.val < j.val := by
                    rcases List.mem_iff_getElem.mp hj with ⟨k, hk, rfl⟩
                    rw [List.getElem_drop, List.getElem_finRange]
                    show i.val < i.val + 1 + k
                    omega
                  exact decide_eq_true (fun eq => by subst eq; omega)
                rw [hTake, hDrop]
              rw [hLeft]
              apply List.ext_getElem
              · simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]
                have := i.isLt; omega
              · intro k hk1 hk2
                have hkm : k < m := by simpa using hk2
                simp only [List.getElem_map, List.getElem_finRange]
                have hlenT : ((List.finRange (m + 1)).take i.val).length = i.val := by
                  simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]
                by_cases hlt : k < i.val
                · rw [List.getElem_append_left (by omega),
                    List.getElem_take, List.getElem_finRange]
                  apply Fin.ext
                  show k = (Kernel.laneSkip i ⟨k, hkm⟩).val
                  unfold Kernel.laneSkip
                  simp only [hlt, ↓reduceIte]
                · rw [List.getElem_append_right (by omega),
                    List.getElem_drop, List.getElem_finRange]
                  apply Fin.ext
                  show i.val + 1 + (k - ((List.finRange (m + 1)).take i.val).length) =
                    (Kernel.laneSkip i ⟨k, hkm⟩).val
                  unfold Kernel.laneSkip
                  simp only [hlt, ↓reduceIte]
                  omega
            rw [eqList f, eqList (fun pos => f (Kernel.laneSkip i pos)),
              listSum_split_at (List.finRange (m + 1)) i f (List.nodup_finRange _) (List.mem_finRange i),
              filterSkip, List.map_map, add_comm]
            rfl
          unfold sqNorm
          rw [dotVector_eq_finSum, dotVector_eq_finSum, sumSplit]
          congr 1
          · unfold subVector; rw [Kernel.laneInsert_self]
          · congr 1; funext pos
            unfold subVector Kernel.laneInsert Kernel.laneOther Kernel.laneSkip
            by_cases hlt : pos.val < i.val
            · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            · have hgt : i.val < pos.val + 1 := by omega
              have hnot : ¬ pos.val + 1 < i.val := by omega
              simp only [hlt, ↓reduceIte, hnot, hgt, ↓reduceDIte, Nat.add_sub_cancel]
        have factorPair : ∀ pair : Carrier × (Fin m → Carrier),
            mul (rbfSteinFeature score a (Kernel.laneInsert i pair) x i)
              (rbfSteinFeature score a (Kernel.laneInsert i pair) y i) =
            mul (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) pair.1)))
                  (exp (neg (mul a (mul (sub (x i) pair.1) (sub (x i) pair.1))))))
                (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) pair.1)))
                  (exp (neg (mul a (mul (sub (y i) pair.1) (sub (y i) pair.1)))))))
              (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest)) := by
          intro pair
          unfold rbfSteinFeature rbfFeature
          have negAdd : ∀ u v : Carrier, neg (add u v) = add (neg u) (neg v) := fun _ _ => by real_grind
          rw [Kernel.laneInsert_self, sqLane x pair, sqLane y pair,
            mul_add, mul_add, negAdd, negAdd, exp_add, exp_add]
          real_grind
        have kFactor : (rbfKernelPrec (m + 1) a).k x y =
            mul (exp (neg (mul (half a) (mul (sub (x i) (y i)) (sub (x i) (y i))))))
              ((rbfKernelPrec m a).k xRest yRest) := by
          have sqSplit := sqLane x (y i, yRest)
          have eqIns : Kernel.laneInsert i (y i, yRest) = y := by
            have h := Kernel.laneInsert_split i y
            exact h
          rw [eqIns] at sqSplit
          show exp (neg (mul (half a) (sqNorm (subVector x y)))) =
            mul (exp (neg (mul (half a) (mul (sub (x i) (y i)) (sub (x i) (y i))))))
              (exp (neg (mul (half a) (sqNorm (subVector xRest yRest)))))
          have negAdd : ∀ u v : Carrier, neg (add u v) = add (neg u) (neg v) := fun _ _ => by real_grind
          rw [sqSplit, mul_add, negAdd, exp_add]
        have prodInt : HasRealIntegral (Measure.prod volume (volumePi m) (volumePiSFinite m))
            (fun pair => mul (rbfSteinFeature score a (Kernel.laneInsert i pair) x i)
              (rbfSteinFeature score a (Kernel.laneInsert i pair) y i))
            (mul (powNat (rbfConvNorm a) (m + 1))
              (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
                (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
                  (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
                ((rbfKernelPrec (m + 1) a).k x y))) := by
          have mL : MeasurableMap borel borel
              (fun w => mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) w)))
                  (exp (neg (mul a (mul (sub (x i) w) (sub (x i) w))))))
                (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) w)))
                  (exp (neg (mul a (mul (sub (y i) w) (sub (y i) w))))))) := hI.measurable
          have mR : MeasurableMap (Space.pi fun _ : Fin m => borel) borel
              (fun w => mul (rbfFeature a w xRest) (rbfFeature a w yRest)) := hRest.measurable
          have mP : MeasurableMap (Space.product borel (Space.pi fun _ : Fin m => borel)) borel
              (fun pair => mul (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) pair.1)))
                    (exp (neg (mul a (mul (sub (x i) pair.1) (sub (x i) pair.1))))))
                  (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) pair.1)))
                    (exp (neg (mul a (mul (sub (y i) pair.1) (sub (y i) pair.1)))))))
                (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest))) :=
            fun {set} hset => measurable_mul (MeasurableMap.comp mL (Space.first_measurable _ _))
              (MeasurableMap.comp mR (Space.second_measurable _ _)) hset
          have sL := Exists.elim hI fun p _ => p.lintegral_abs_finite
          have sR := Exists.elim hRest fun p _ => p.lintegral_abs_finite
          have pSize : ENNReal.Finite (lintegral (Measure.prod volume (volumePi m) (volumePiSFinite m))
              (fun pair => ENNReal.ofReal (abs (mul (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) pair.1)))
                    (exp (neg (mul a (mul (sub (x i) pair.1) (sub (x i) pair.1))))))
                  (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) pair.1)))
                    (exp (neg (mul a (mul (sub (y i) pair.1) (sub (y i) pair.1)))))))
                (mul (rbfFeature a pair.2 xRest) (rbfFeature a pair.2 yRest)))))) := by
            rw [lintegral_prod volume (volumePi m) (volumePiSFinite m) (abs_measurable mP)]
            have innerEq : (fun w0 => lintegral (volumePi m) (fun wRest =>
                  ENNReal.ofReal (abs (mul (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) w0)))
                      (exp (neg (mul a (mul (sub (x i) w0) (sub (x i) w0))))))
                    (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) w0)))
                      (exp (neg (mul a (mul (sub (y i) w0) (sub (y i) w0)))))))
                    (mul (rbfFeature a wRest xRest) (rbfFeature a wRest yRest)))))) =
                fun w0 => ENNReal.mul
                  (lintegral (volumePi m) (fun wRest => ENNReal.ofReal (abs (mul (rbfFeature a wRest xRest)
                    (rbfFeature a wRest yRest)))))
                  (ENNReal.ofReal (abs (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) w0)))
                      (exp (neg (mul a (mul (sub (x i) w0) (sub (x i) w0))))))
                    (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) w0)))
                      (exp (neg (mul a (mul (sub (y i) w0) (sub (y i) w0))))))))) := by
              funext w0
              let cW := mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) w0)))
                  (exp (neg (mul a (mul (sub (x i) w0) (sub (x i) w0))))))
                (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) w0)))
                  (exp (neg (mul a (mul (sub (y i) w0) (sub (y i) w0))))))
              have eqM : (fun wRest => ENNReal.ofReal (abs (mul cW (mul (rbfFeature a wRest xRest)
                    (rbfFeature a wRest yRest))))) =
                  fun wRest => ENNReal.mul
                    (ENNReal.ofReal (abs cW))
                    (ENNReal.ofReal (abs (mul (rbfFeature a wRest xRest) (rbfFeature a wRest yRest)))) := by
                funext wRest; rw [abs_mul, ofReal_mul (abs_nonnegative _) (abs_nonnegative _)]
              rw [eqM, lintegral_smul _ _ (abs_measurable mR), ENNReal.mul_comm]
            rw [innerEq, lintegral_smul _ _ (abs_measurable mL)]
            exact ENNReal.mul_finite sR sL
          have hFub := hasRealIntegral_prod volume (volumePi m) (volumePiSFinite m) mP pSize
            (Measure.ae_of_forall fun w0 => hRest.smul
              (mul (mul (sub (score x i) (mul (mul (selection.ofRat 2) a) (sub (x i) w0)))
                  (exp (neg (mul a (mul (sub (x i) w0) (sub (x i) w0))))))
                (mul (sub (score y i) (mul (mul (selection.ofRat 2) a) (sub (y i) w0)))
                  (exp (neg (mul a (mul (sub (y i) w0) (sub (y i) w0))))))))
            ((hI.smul _).congr fun w0 => mul_comm _ _)
          have eqVal : mul (mul (powNat (rbfConvNorm a) m) ((rbfKernelPrec m a).k xRest yRest))
              (mul (rbfConvNorm a)
                (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
                  (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
                    (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
                  (exp (neg (mul (half a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))) =
              mul (powNat (rbfConvNorm a) (m + 1))
                (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
                  (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
                    (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
                  ((rbfKernelPrec (m + 1) a).k x y)) := by
            rw [kFactor]
            show _ = mul (mul (rbfConvNorm a) (powNat (rbfConvNorm a) m)) _
            real_grind
          rw [eqVal] at hFub
          exact hFub.congr fun pair => (factorPair pair).symm
        have targetMeas : MeasurableMap (Space.pi fun _ : Fin (m + 1) => borel) borel
            (fun w => mul (rbfSteinFeature score a w x i) (rbfSteinFeature score a w y i)) := by
          have fMeas : ∀ z : Fin (m + 1) → Carrier,
              MeasurableMap (Space.pi fun _ : Fin (m + 1) => borel) borel
                (fun w => rbfSteinFeature score a w z i) := fun z => by
            have eqS : (fun w => rbfSteinFeature score a w z i) =
                fun w => mul (sub (score z i) (mul (mul (selection.ofRat 2) a) (sub (z i) (w i))))
                  (exp (neg (mul a (finSum (fun j => mul (sub (z j) (w j)) (sub (z j) (w j))))))) :=
              funext fun w => by unfold rbfSteinFeature rbfFeature sqNorm; rw [dotVector_eq_finSum]; rfl
            rw [eqS]
            have termMeas : ∀ j : Fin (m + 1),
                MeasurableMap (Space.pi fun _ : Fin (m + 1) => borel) borel
                  (fun w => mul (sub (z j) (w j)) (sub (z j) (w j))) := fun j =>
              measurable_mul
                (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel (z j))
                  (Space.coordinate_measurable (fun _ : Fin (m + 1) => borel) j))
                (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel (z j))
                  (Space.coordinate_measurable (fun _ : Fin (m + 1) => borel) j))
            exact fun {set} hset => measurable_mul
              (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel (score z i))
                (measurable_mul (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel (mul (selection.ofRat 2) a))
                  (measurable_sub (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel (z i))
                    (Space.coordinate_measurable (fun _ : Fin (m + 1) => borel) i))))
              (MeasurableMap.comp exp_measurable (MeasurableMap.comp neg_measurable
                (measurable_mul (MeasurableMap.constant (Space.pi fun _ : Fin (m + 1) => borel) borel a)
                  (measurable_finSum termMeas)))) hset
          exact fun {set} hset => measurable_mul (fMeas x) (fMeas y) hset
        rw [volumePi_eq_map_laneInsert m i]
        exact hasRealIntegral_map _ (Kernel.laneInsert i) (Kernel.laneInsert_measurable i)
          targetMeas prodInt
  have summed := (hasRealIntegral_finSum coordInt).smul (inverse (powNat (rbfConvNorm a) d))
  have valEq : mul (inverse (powNat (rbfConvNorm a) d))
      (finSum fun i => mul (powNat (rbfConvNorm a) d)
        (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
          (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
            (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
          ((rbfKernelPrec d a).k x y))) =
      steinKernel score (rbfKernelPrec d a) x y := by
    rw [← finSum_smul]
    have simpInner : (fun i : Fin d => mul (inverse (powNat (rbfConvNorm a) d))
          (mul (powNat (rbfConvNorm a) d)
            (mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
              (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
                (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
              ((rbfKernelPrec d a).k x y)))) =
        fun i => mul (add (add (mul (score x i) (score y i)) (mul (score x i) (mul a (sub (x i) (y i)))))
          (add (mul (neg (mul a (sub (x i) (y i)))) (score y i))
            (sub a (mul (mul a a) (mul (sub (x i) (y i)) (sub (x i) (y i)))))))
          ((rbfKernelPrec d a).k x y) :=
      funext fun i => by rw [← mul_assoc, inverse_mul_cancel (nonzero_of_positive ZPowPos), one_mul]
    rw [simpInner]
    unfold steinKernel rbfKernelPrec
    dsimp only
    rw [dotVector_eq_finSum (score x) (score y), dotVector_eq_finSum (score x),
      dotVector_eq_finSum _ (score y)]
    have f1 : mul (finSum (fun i => mul (score x i) (score y i)))
        (exp (neg (mul (half a) (sqNorm (subVector x y))))) =
        finSum (fun i => mul (mul (score x i) (score y i))
          (exp (neg (mul (half a) (sqNorm (subVector x y)))))) := by
      rw [mul_comm, ← finSum_smul]; congr 1; funext i; exact mul_comm _ _
    rw [f1, ← finSum_add, ← finSum_add, ← finSum_add]
    congr 1; funext i; real_grind
  rw [valEq] at summed
  refine summed.congr fun w => ?_
  rw [dotVector_eq_finSum, ← finSum_smul]
  congr 1; funext i
  rw [← invSqEq]
  real_grind

/-- Finite-sample V-statistic non-negativity for the precision-parameterized RBF Stein kernel. -/
@[trust_claim] theorem rbfPrec_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) {a : Carrier} (ha : le zero a)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (steinKernel score (rbfKernelPrec d a)) xs) := by
  by_cases ha0 : a = zero
  · subst ha0
    have eqDot : ∀ x y, steinKernel score (rbfKernelPrec d zero) x y =
        FiniteVector.dotVector (score x) (score y) := by
      intro x y
      unfold steinKernel rbfKernelPrec
      dsimp only
      have hhalf0 : half zero = zero := by
        have h := add_half zero; real_grind
      rw [hhalf0, zero_mul, neg_zero, exp_zero, mul_one]
      have hz1 : (fun i : Fin d => mul (mul zero (sub (x i) (y i))) one) = fun _ => zero :=
        funext fun _ => by rw [zero_mul, zero_mul]
      have hz2 : (fun i : Fin d => mul (neg (mul zero (sub (x i) (y i)))) one) = fun _ => zero :=
        funext fun _ => by rw [zero_mul, neg_zero, zero_mul]
      have hz3 : (fun i : Fin d => mul (sub zero (mul (mul zero zero) (mul (sub (x i) (y i)) (sub (x i) (y i))))) one) =
          fun _ => zero := funext fun _ => by rw [zero_mul, zero_mul, sub_self, zero_mul]
      rw [hz1, hz2, hz3, dotVector_eq_finSum (score x) (fun _ => zero),
        dotVector_eq_finSum (fun _ => zero) (score y), finSum_zero]
      have dz1 : finSum (fun i : Fin d => mul (score x i) zero) = zero := by
        have eq0 : (fun i : Fin d => mul (score x i) zero) = fun _ => zero := funext fun _ => mul_zero _
        rw [eq0, finSum_zero]
      have dz2 : finSum (fun i : Fin d => mul zero (score y i)) = zero := by
        have eq0 : (fun i : Fin d => mul zero (score y i)) = fun _ => zero := funext fun _ => zero_mul _
        rw [eq0, finSum_zero]
      rw [dz1, dz2, add_zero, add_zero, add_zero]
    unfold vStatistic
    have eqV : vStatSum n (steinKernel score (rbfKernelPrec d zero)) xs =
        vStatSum n (fun x y => FiniteVector.dotVector (score x) (score y)) xs := by
      unfold vStatSum
      congr 1; apply List.map_congr_left; intro i _
      congr 1; apply List.map_congr_left; intro j _
      exact eqDot (xs i) (xs j)
    rw [eqV, vStatSum_dotVector_eq_sqNorm]
    exact div_nonnegative (sqNorm_nonneg _) (by
      rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg)
  · have aPos : lt zero a := ⟨ha, fun rev => ha0 (le_antisymm rev ha)⟩
    exact vStatistic_nonneg_of_integral_features (rbf_steinKernel_integral_rep score aPos) n xs

/-- Finite-sample V-statistic non-negativity for the bandwidth-`σ` RBF Stein kernel. -/
@[trust_claim] theorem rbf_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) {sigma : Carrier} (hSigma : lt zero sigma)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (steinKernel score (rbfKernel d sigma)) xs) :=
  rbfPrec_vStatistic_nonneg score
    (le_of_lt (inverse_of_positive_positive (mul_positive hSigma hSigma))) n xs

/-- Inverse multiquadric (IMQ) kernel `k_c(x, y) = (c² + ‖x - y‖²)^(-1/2)` for `c > 0`. -/
@[expose] noncomputable def imqKernel (d : Nat) (c : Carrier) (hc : lt zero c) : DiffKernel d where
  k x y := inverse (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector x y))))).val
  gradX x y i :=
    let r2 := add (mul c c) (sqNorm (subVector x y))
    let r := (sqrt (NNReal.ofReal r2)).val
    neg (div (sub (x i) (y i)) (mul r r2))
  gradY x y i :=
    let r2 := add (mul c c) (sqNorm (subVector x y))
    let r := (sqrt (NNReal.ofReal r2)).val
    div (sub (x i) (y i)) (mul r r2)
  mixedDiag x y i :=
    let r2 := add (mul c c) (sqNorm (subVector x y))
    let r := (sqrt (NNReal.ofReal r2)).val
    sub (inverse (mul r r2))
      (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
        (mul r (mul r2 r2)))
  symm x y := by
    have sqSymm : ∀ {n : Nat} (u v : Fin n → Carrier),
        sqNorm (subVector u v) = sqNorm (subVector v u) := by
      intro n u v
      induction n with
      | zero => rfl
      | succ m ih =>
          show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
              (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
            add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
              (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
          rw [ih]; congr 1; real_grind
    rw [sqSymm x y]
  gradX_spec x y i := by
    let r2 := add (mul c c) (sqNorm (subVector x y))
    have r2Pos : lt zero r2 := lt_of_lt_of_le (mul_positive hc hc) (by
      have h := sqNorm_nonneg (subVector x y)
      show le (mul c c) (add (mul c c) _); real_grind)
    let r := (sqrt (NNReal.ofReal r2)).val
    have rPos : lt zero r := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal r2))
      rw [NNReal.toReal_ofReal r2Pos.1]; exact r2Pos)
    have rSq : mul r r = r2 := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal r2))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal r2Pos.1] at h
      exact h
    have dR2 := hasDerivative_add (hasDerivative_const (mul c c) (x i))
      (hasPartialDerivative_sqNorm_sub x y i)
    rw [zero_add] at dR2
    have r2Eq : add (mul c c) (sqNorm (subVector (updateCoord x i (x i)) y)) = r2 := by
      rw [updateCoord_id]
    have dR := hasDerivative_comp (by rw [r2Eq]; exact sqrt_hasDerivative r2 r2Pos) dR2
    have dInv := hasDerivative_inverse dR (by rw [updateCoord_id]; exact nonzero_of_positive rPos)
    rw [updateCoord_id] at dInv
    have eqS : neg (div (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (x i) (y i))))
        (mul r r)) = neg (div (sub (x i) (y i)) (mul r r2)) := by
      rw [rSq]
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have twoNe : add one one ≠ zero := by rw [← h2]; exact nonzero_of_positive ofRat_two_positive
      have rNe : r ≠ zero := nonzero_of_positive rPos
      have r2Ne : r2 ≠ zero := nonzero_of_positive r2Pos
      congr 1
      apply mul_right_cancel_of_nonzero (mul_nonzero_of_nonzero rNe r2Ne)
      rw [div_mul_cancel _ (mul_nonzero_of_nonzero rNe r2Ne), h2,
        inverse_mul twoNe rNe, div_eq_mul_inverse]
      calc
        mul (mul (mul (mul (inverse (add one one)) (inverse r)) (mul (add one one) (sub (x i) (y i)))) (inverse r2))
            (mul r r2)
            = mul (mul (inverse (add one one)) (add one one))
                (mul (mul (inverse r) r) (mul (mul (inverse r2) r2) (sub (x i) (y i)))) := by real_grind
        _ = sub (x i) (y i) := by
              rw [inverse_mul_cancel twoNe, inverse_mul_cancel rNe, inverse_mul_cancel r2Ne,
                one_mul, one_mul, one_mul]
    rwa [eqS] at dInv
  gradY_spec x y i := by
    have sqSymm : ∀ z : Fin d → Carrier, sqNorm (subVector x z) = sqNorm (subVector z x) := by
      intro z
      have h : ∀ {n : Nat} (u v : Fin n → Carrier),
          sqNorm (subVector u v) = sqNorm (subVector v u) := by
        intro n u v
        induction n with
        | zero => rfl
        | succ m ih =>
            show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
                (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
              add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
                (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
            rw [ih]; congr 1; real_grind
      exact h x z
    let r2 := add (mul c c) (sqNorm (subVector x y))
    have r2Pos : lt zero r2 := lt_of_lt_of_le (mul_positive hc hc) (by
      have h := sqNorm_nonneg (subVector x y)
      show le (mul c c) (add (mul c c) _); real_grind)
    let r := (sqrt (NNReal.ofReal r2)).val
    have rPos : lt zero r := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal r2))
      rw [NNReal.toReal_ofReal r2Pos.1]; exact r2Pos)
    have rSq : mul r r = r2 := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal r2))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal r2Pos.1] at h
      exact h
    have eqF : (fun t => inverse (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector x (updateCoord y i t)))))).val) =
        fun t => inverse (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (updateCoord y i t) x))))).val :=
      funext fun t => by rw [sqSymm]
    unfold HasPartialDerivative
    rw [eqF]
    have dR2 := hasDerivative_add (hasDerivative_const (mul c c) (y i))
      (hasPartialDerivative_sqNorm_sub y x i)
    rw [zero_add] at dR2
    have r2Symm : add (mul c c) (sqNorm (subVector (updateCoord y i (y i)) x)) = r2 := by
      rw [updateCoord_id, ← sqSymm y]
    have dR := hasDerivative_comp (by rw [r2Symm]; exact sqrt_hasDerivative r2 r2Pos) dR2
    have dInv := hasDerivative_inverse dR (by rw [r2Symm]; exact nonzero_of_positive rPos)
    rw [r2Symm] at dInv
    have eqS : neg (div (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (y i) (x i))))
        (mul r r)) = div (sub (x i) (y i)) (mul r r2) := by
      rw [rSq]
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have twoNe : add one one ≠ zero := by rw [← h2]; exact nonzero_of_positive ofRat_two_positive
      have rNe : r ≠ zero := nonzero_of_positive rPos
      have r2Ne : r2 ≠ zero := nonzero_of_positive r2Pos
      apply mul_right_cancel_of_nonzero (mul_nonzero_of_nonzero rNe r2Ne)
      rw [div_mul_cancel _ (mul_nonzero_of_nonzero rNe r2Ne), h2,
        inverse_mul twoNe rNe, div_eq_mul_inverse]
      calc
        mul (neg (mul (mul (mul (inverse (add one one)) (inverse r)) (mul (add one one) (sub (y i) (x i)))) (inverse r2)))
            (mul r r2)
            = mul (mul (inverse (add one one)) (add one one))
                (mul (mul (inverse r) r) (mul (mul (inverse r2) r2) (neg (sub (y i) (x i))))) := by real_grind
        _ = neg (sub (y i) (x i)) := by
              rw [inverse_mul_cancel twoNe, inverse_mul_cancel rNe, inverse_mul_cancel r2Ne,
                one_mul, one_mul, one_mul]
        _ = sub (x i) (y i) := by real_grind
    rwa [eqS] at dInv
  mixedDiag_spec_x x y i := by
    let r2 := add (mul c c) (sqNorm (subVector x y))
    have r2Pos : lt zero r2 := lt_of_lt_of_le (mul_positive hc hc) (by
      have h := sqNorm_nonneg (subVector x y)
      show le (mul c c) (add (mul c c) _); real_grind)
    let r := (sqrt (NNReal.ofReal r2)).val
    have rPos : lt zero r := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal r2))
      rw [NNReal.toReal_ofReal r2Pos.1]; exact r2Pos)
    have rSq : mul r r = r2 := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal r2))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal r2Pos.1] at h
      exact h
    have rNe : r ≠ zero := nonzero_of_positive rPos
    have r2Ne : r2 ≠ zero := nonzero_of_positive r2Pos
    have dNum := hasDerivative_sub (hasDerivative_identity (x i)) (hasDerivative_const (y i) (x i))
    have dR2 := hasDerivative_add (hasDerivative_const (mul c c) (x i))
      (hasPartialDerivative_sqNorm_sub x y i)
    rw [zero_add] at dR2
    have r2Eq : add (mul c c) (sqNorm (subVector (updateCoord x i (x i)) y)) = r2 := by
      rw [updateCoord_id]
    have dR := hasDerivative_comp (by rw [r2Eq]; exact sqrt_hasDerivative r2 r2Pos) dR2
    have dDen := hasDerivative_mul dR dR2
    rw [updateCoord_id] at dDen
    have dQuot := hasDerivative_div dNum dDen (by
      rw [updateCoord_id]; exact mul_nonzero_of_nonzero rNe r2Ne)
    rw [updateCoord_id] at dQuot
    have eqF : (fun t => div (sub (updateCoord x i t i) (y i))
          (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (updateCoord x i t) y))))).val
            (add (mul c c) (sqNorm (subVector (updateCoord x i t) y))))) =
        fun t => div (sub t (y i))
          (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (updateCoord x i t) y))))).val
            (add (mul c c) (sqNorm (subVector (updateCoord x i t) y)))) :=
      funext fun t => by rw [updateCoord_self]
    unfold HasPartialDerivative
    rw [eqF]
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h3 : selection.ofRat 3 = add (add one one) one := by
      rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have twoNe : add one one ≠ zero := by rw [← h2]; exact nonzero_of_positive ofRat_two_positive
    have eqS : div (sub (mul (sub one zero) (mul r r2))
        (mul (sub (x i) (y i))
          (add (mul (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (x i) (y i)))) r2)
            (mul r (mul (selection.ofRat 2) (sub (x i) (y i)))))))
        (mul (mul r r2) (mul r r2)) =
      sub (inverse (mul r r2))
        (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (mul r (mul r2 r2))) := by
      have denNe : mul (mul r r2) (mul r r2) ≠ zero :=
        mul_nonzero_of_nonzero (mul_nonzero_of_nonzero rNe r2Ne) (mul_nonzero_of_nonzero rNe r2Ne)
      have simpMid : mul (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (x i) (y i)))) r2 =
          mul r (sub (x i) (y i)) := by
        rw [h2, inverse_mul twoNe rNe, ← rSq]
        calc
          mul (mul (mul (inverse (add one one)) (inverse r)) (mul (add one one) (sub (x i) (y i)))) (mul r r)
              = mul (mul (inverse (add one one)) (add one one))
                  (mul (mul (inverse r) r) (mul r (sub (x i) (y i)))) := by real_grind
          _ = mul r (sub (x i) (y i)) := by
                rw [inverse_mul_cancel twoNe, inverse_mul_cancel rNe, one_mul, one_mul]
      rw [simpMid]
      apply mul_right_cancel_of_nonzero denNe
      rw [div_mul_cancel _ denNe, sub_mul, div_eq_mul_inverse]
      have t1 : mul (inverse (mul r r2)) (mul (mul r r2) (mul r r2)) = mul r r2 := by
        rw [← mul_assoc, inverse_mul_cancel (mul_nonzero_of_nonzero rNe r2Ne), one_mul]
      have t2 : mul (mul (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (inverse (mul r (mul r2 r2)))) (mul (mul r r2) (mul r r2)) =
          mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i)))) := by
        have eqDen : mul (mul r r2) (mul r r2) = mul r (mul r (mul r2 r2)) := by real_grind
        have den2Ne : mul r (mul r2 r2) ≠ zero :=
          mul_nonzero_of_nonzero rNe (mul_nonzero_of_nonzero r2Ne r2Ne)
        rw [eqDen]
        calc
          mul (mul (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
              (inverse (mul r (mul r2 r2)))) (mul r (mul r (mul r2 r2)))
              = mul (mul (inverse (mul r (mul r2 r2))) (mul r (mul r2 r2)))
                  (mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i))))) := by real_grind
          _ = mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i)))) := by
                rw [inverse_mul_cancel den2Ne, one_mul]
      have subMul : ∀ u v w : Carrier, mul (sub u v) w = sub (mul u w) (mul v w) := fun _ _ _ => by real_grind
      rw [subMul (inverse (mul r r2)), t1, t2, h2, h3]
      real_grind
    rwa [eqS] at dQuot
  mixedDiag_spec_y x y i := by
    have sqSymm : ∀ z : Fin d → Carrier, sqNorm (subVector x z) = sqNorm (subVector z x) := by
      intro z
      have h : ∀ {n : Nat} (u v : Fin n → Carrier),
          sqNorm (subVector u v) = sqNorm (subVector v u) := by
        intro n u v
        induction n with
        | zero => rfl
        | succ m ih =>
            show add (sqNorm (subVector (fun j : Fin m => u j.castSucc) (fun j => v j.castSucc)))
                (mul (sub (u (Fin.last m)) (v (Fin.last m))) (sub (u (Fin.last m)) (v (Fin.last m)))) =
              add (sqNorm (subVector (fun j : Fin m => v j.castSucc) (fun j => u j.castSucc)))
                (mul (sub (v (Fin.last m)) (u (Fin.last m))) (sub (v (Fin.last m)) (u (Fin.last m))))
            rw [ih]; congr 1; real_grind
      exact h x z
    let r2 := add (mul c c) (sqNorm (subVector x y))
    have r2Pos : lt zero r2 := lt_of_lt_of_le (mul_positive hc hc) (by
      have h := sqNorm_nonneg (subVector x y)
      show le (mul c c) (add (mul c c) _); real_grind)
    let r := (sqrt (NNReal.ofReal r2)).val
    have rPos : lt zero r := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal r2))
      rw [NNReal.toReal_ofReal r2Pos.1]; exact r2Pos)
    have rSq : mul r r = r2 := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal r2))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal r2Pos.1] at h
      exact h
    have rNe : r ≠ zero := nonzero_of_positive rPos
    have r2Ne : r2 ≠ zero := nonzero_of_positive r2Pos
    have eqF : (fun t => neg (div (sub (x i) (updateCoord y i t i))
          (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector x (updateCoord y i t)))))).val
            (add (mul c c) (sqNorm (subVector x (updateCoord y i t))))))) =
        fun t => div (sub t (x i))
          (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (updateCoord y i t) x))))).val
            (add (mul c c) (sqNorm (subVector (updateCoord y i t) x)))) := by
      funext t
      rw [updateCoord_self, sqSymm]
      rw [div_eq_mul_inverse, div_eq_mul_inverse]
      real_grind
    unfold HasPartialDerivative
    rw [eqF]
    have dNum := hasDerivative_sub (hasDerivative_identity (y i)) (hasDerivative_const (x i) (y i))
    have dR2 := hasDerivative_add (hasDerivative_const (mul c c) (y i))
      (hasPartialDerivative_sqNorm_sub y x i)
    rw [zero_add] at dR2
    have r2Symm : add (mul c c) (sqNorm (subVector (updateCoord y i (y i)) x)) = r2 := by
      rw [updateCoord_id, ← sqSymm y]
    have dR := hasDerivative_comp (by rw [r2Symm]; exact sqrt_hasDerivative r2 r2Pos) dR2
    have dDen := hasDerivative_mul dR dR2
    rw [r2Symm] at dDen
    have dQuot := hasDerivative_div dNum dDen (by
      rw [r2Symm]; exact mul_nonzero_of_nonzero rNe r2Ne)
    rw [r2Symm] at dQuot
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h3 : selection.ofRat 3 = add (add one one) one := by
      rw [← ofRat_one, ← ofRat_add, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have twoNe : add one one ≠ zero := by rw [← h2]; exact nonzero_of_positive ofRat_two_positive
    have eqS : div (sub (mul (sub one zero) (mul r r2))
        (mul (sub (y i) (x i))
          (add (mul (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (y i) (x i)))) r2)
            (mul r (mul (selection.ofRat 2) (sub (y i) (x i)))))))
        (mul (mul r r2) (mul r r2)) =
      sub (inverse (mul r r2))
        (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (mul r (mul r2 r2))) := by
      have denNe : mul (mul r r2) (mul r r2) ≠ zero :=
        mul_nonzero_of_nonzero (mul_nonzero_of_nonzero rNe r2Ne) (mul_nonzero_of_nonzero rNe r2Ne)
      have simpMid : mul (mul (inverse (mul (add one one) r)) (mul (selection.ofRat 2) (sub (y i) (x i)))) r2 =
          mul r (sub (y i) (x i)) := by
        rw [h2, inverse_mul twoNe rNe, ← rSq]
        calc
          mul (mul (mul (inverse (add one one)) (inverse r)) (mul (add one one) (sub (y i) (x i)))) (mul r r)
              = mul (mul (inverse (add one one)) (add one one))
                  (mul (mul (inverse r) r) (mul r (sub (y i) (x i)))) := by real_grind
          _ = mul r (sub (y i) (x i)) := by
                rw [inverse_mul_cancel twoNe, inverse_mul_cancel rNe, one_mul, one_mul]
      rw [simpMid]
      apply mul_right_cancel_of_nonzero denNe
      rw [div_mul_cancel _ denNe, sub_mul, div_eq_mul_inverse]
      have t1 : mul (inverse (mul r r2)) (mul (mul r r2) (mul r r2)) = mul r r2 := by
        rw [← mul_assoc, inverse_mul_cancel (mul_nonzero_of_nonzero rNe r2Ne), one_mul]
      have t2 : mul (mul (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (inverse (mul r (mul r2 r2)))) (mul (mul r r2) (mul r r2)) =
          mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i)))) := by
        have eqDen : mul (mul r r2) (mul r r2) = mul r (mul r (mul r2 r2)) := by real_grind
        have den2Ne : mul r (mul r2 r2) ≠ zero :=
          mul_nonzero_of_nonzero rNe (mul_nonzero_of_nonzero r2Ne r2Ne)
        rw [eqDen]
        calc
          mul (mul (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
              (inverse (mul r (mul r2 r2)))) (mul r (mul r (mul r2 r2)))
              = mul (mul (inverse (mul r (mul r2 r2))) (mul r (mul r2 r2)))
                  (mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i))))) := by real_grind
          _ = mul (selection.ofRat 3) (mul r (mul (sub (x i) (y i)) (sub (x i) (y i)))) := by
                rw [inverse_mul_cancel den2Ne, one_mul]
      have subMul : ∀ u v w : Carrier, mul (sub u v) w = sub (mul u w) (mul v w) := fun _ _ _ => by real_grind
      rw [subMul (inverse (mul r r2)), t1, t2, h2, h3]
      real_grind
    rwa [eqS] at dQuot
where
  mul_nonzero_of_nonzero {u v : Carrier} (hu : u ≠ zero) (hv : v ≠ zero) : mul u v ≠ zero := by
    intro h0
    rcases mul_eq_zero_iff.mp h0 with h | h
    · exact hu h
    · exact hv h

/-- Exact Gaussian scale-mixture representation of the IMQ Stein kernel over
RBF Stein kernels: `u_p^{IMQ(c)}(x, y) = (1 / √π) ∫ exp(-c² t²) u_p^{RBF(2 t²)}(x, y) dt`. -/
@[trust_claim] theorem imq_steinKernel_mixture_rep {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) {c : Carrier} (hc : lt zero c)
    (x y : Fin d → Carrier) :
    HasRealIntegral volume
      (fun t => mul (inverse (sqrt (NNReal.ofReal pi)).val)
        (mul (exp (neg (mul (mul c c) (mul t t))))
          (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) x y)))
      (steinKernel score (imqKernel d c hc) x y) := by
  let A := add (mul c c) (sqNorm (subVector x y))
  have hA : lt zero A := lt_of_lt_of_le (mul_positive hc hc) (by
    have h := sqNorm_nonneg (subVector x y)
    show le (mul c c) (add (mul c c) _); real_grind)
  let r := (sqrt (NNReal.ofReal A)).val
  have rPos : lt zero r := sqrt_positive _ (by
    change lt zero (NNReal.toReal (NNReal.ofReal A))
    rw [NNReal.toReal_ofReal hA.1]; exact hA)
  have rSq : mul r r = A := by
    have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal A))
    rw [NNReal.toReal_mul, NNReal.toReal_ofReal hA.1] at h
    exact h
  have sqrtPiPos : lt zero (sqrt (NNReal.ofReal pi)).val := sqrt_positive _ (by
    change lt zero (NNReal.toReal (NNReal.ofReal pi))
    rw [NNReal.toReal_ofReal pi_positive.1]; exact pi_positive)
  have sqrtRatio : mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val =
      inverse r := by
    have lhsPos : lt zero (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) :=
      mul_positive (inverse_of_positive_positive sqrtPiPos)
        (sqrt_positive _ (by
          change lt zero (NNReal.toReal (NNReal.ofReal (div pi A)))
          rw [NNReal.toReal_ofReal (div_nonnegative pi_positive.1 hA.1)]
          exact div_positive pi_positive hA))
    have rhsPos : lt zero (inverse r) := inverse_of_positive_positive rPos
    have sqrtPiSq : mul (sqrt (NNReal.ofReal pi)).val (sqrt (NNReal.ofReal pi)).val = pi := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal pi))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal pi_positive.1] at h
      exact h
    have sqrtRatioSq : mul (sqrt (NNReal.ofReal (div pi A))).val (sqrt (NNReal.ofReal (div pi A))).val = div pi A := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal (div pi A)))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal (div_nonnegative pi_positive.1 hA.1)] at h
      exact h
    have sqEq : mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
        (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) =
        mul (inverse r) (inverse r) := by
      have sqrtPiNe : (sqrt (NNReal.ofReal pi)).val ≠ zero := nonzero_of_positive sqrtPiPos
      have rNe : r ≠ zero := nonzero_of_positive rPos
      have piNe : pi ≠ zero := nonzero_of_positive pi_positive
      have invPiSq : mul (inverse (sqrt (NNReal.ofReal pi)).val) (inverse (sqrt (NNReal.ofReal pi)).val) = inverse pi := by
        rw [← inverse_mul sqrtPiNe sqrtPiNe, sqrtPiSq]
      have invRSq : mul (inverse r) (inverse r) = inverse A := by
        rw [← inverse_mul rNe rNe, rSq]
      calc
        mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
            (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
            = mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (inverse (sqrt (NNReal.ofReal pi)).val))
                (mul (sqrt (NNReal.ofReal (div pi A))).val (sqrt (NNReal.ofReal (div pi A))).val) := by real_grind
        _ = mul (inverse pi) (div pi A) := by rw [invPiSq, sqrtRatioSq]
        _ = inverse A := by rw [div_eq_mul_inverse, ← mul_assoc, inverse_mul_cancel piNe, one_mul]
        _ = mul (inverse r) (inverse r) := invRSq.symm
    have diffZero : mul (sub (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) (inverse r))
        (add (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) (inverse r)) = zero := by
      have factor : mul (sub (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) (inverse r))
          (add (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val) (inverse r)) =
          sub (mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
              (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val))
            (mul (inverse r) (inverse r)) := by real_grind
      rw [factor, sqEq, sub_self]
    rcases mul_eq_zero_iff.mp diffZero with h0 | h0
    · real_grind
    · exact absurd h0 (nonzero_of_positive (add_positive lhsPos rhsPos))
  have m0 := (gaussian_zeroth_moment hA).smul (inverse (sqrt (NNReal.ofReal pi)).val)
  rw [sqrtRatio] at m0
  have m2 := (gaussian_second_moment hA).smul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
  have m2Val : mul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
      (mul (inverse (mul (selection.ofRat 2) A)) (sqrt (NNReal.ofReal (div pi A))).val) =
      inverse (mul r A) := by
    have twoNe : selection.ofRat 2 ≠ zero := nonzero_of_positive ofRat_two_positive
    have ANe : A ≠ zero := nonzero_of_positive hA
    have rNe : r ≠ zero := nonzero_of_positive rPos
    rw [inverse_mul twoNe ANe, inverse_mul rNe ANe]
    calc
      mul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
          (mul (mul (inverse (selection.ofRat 2)) (inverse A)) (sqrt (NNReal.ofReal (div pi A))).val)
          = mul (mul (selection.ofRat 2) (inverse (selection.ofRat 2)))
              (mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
                (inverse A)) := by real_grind
      _ = mul (inverse r) (inverse A) := by rw [mul_inverse_cancel twoNe, sqrtRatio, one_mul]
  rw [m2Val] at m2
  have m4 := (gaussian_fourth_moment hA).smul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
  have m4Val : mul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
      (mul (div (selection.ofRat 3) (mul (selection.ofRat 4) (mul A A))) (sqrt (NNReal.ofReal (div pi A))).val) =
      div (selection.ofRat 3) (mul r (mul A A)) := by
    have fourPos : lt zero (selection.ofRat 4) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff 0 4).mpr (by decide +kernel)
    have fourNe : selection.ofRat 4 ≠ zero := nonzero_of_positive fourPos
    have A2Ne : mul A A ≠ zero := nonzero_of_positive (mul_positive hA hA)
    have rNe : r ≠ zero := nonzero_of_positive rPos
    rw [div_eq_mul_inverse (selection.ofRat 3), div_eq_mul_inverse (selection.ofRat 3),
      inverse_mul fourNe A2Ne, inverse_mul rNe A2Ne]
    calc
      mul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
          (mul (mul (selection.ofRat 3) (mul (inverse (selection.ofRat 4)) (inverse (mul A A))))
            (sqrt (NNReal.ofReal (div pi A))).val)
          = mul (mul (selection.ofRat 4) (inverse (selection.ofRat 4)))
              (mul (selection.ofRat 3)
                (mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
                  (inverse (mul A A)))) := by real_grind
      _ = mul (selection.ofRat 3) (mul (inverse r) (inverse (mul A A))) := by
            rw [mul_inverse_cancel fourNe, sqrtRatio, one_mul]
  rw [m4Val] at m4
  let C0 := FiniteVector.dotVector (score x) (score y)
  let C1 := add (FiniteVector.dotVector (score x) (subVector x y))
      (add (neg (FiniteVector.dotVector (subVector x y) (score y))) (finSum (fun _ : Fin d => one)))
  let C2 := neg (sqNorm (subVector x y))
  have combined := ((m0.smul C0).add (m2.smul C1)).add (m4.smul C2)
  have valEq : add (add (mul C0 (inverse r)) (mul C1 (inverse (mul r A))))
      (mul C2 (div (selection.ofRat 3) (mul r (mul A A)))) =
      steinKernel score (imqKernel d c hc) x y := by
    have eqC2 : C2 = neg (finSum (fun i => mul (subVector x y i) (subVector x y i))) := by
      unfold C2 sqNorm; rw [dotVector_eq_finSum]
    rw [eqC2]
    unfold C0 C1 steinKernel imqKernel
    dsimp only
    rw [dotVector_eq_finSum (score x) (subVector x y), dotVector_eq_finSum (subVector x y) (score y),
      dotVector_eq_finSum (score x) (fun i => div (sub (x i) (y i)) (mul r A)),
      dotVector_eq_finSum (fun i => neg (div (sub (x i) (y i)) (mul r A))) (score y)]
    have s1 : mul (finSum (fun i => mul (score x i) (subVector x y i))) (inverse (mul r A)) =
        finSum (fun i => mul (score x i) (div (sub (x i) (y i)) (mul r A))) := by
      rw [mul_comm, ← finSum_smul]; congr 1; funext i; unfold subVector; rw [div_eq_mul_inverse]; real_grind
    have s2 : mul (neg (finSum (fun i => mul (subVector x y i) (score y i)))) (inverse (mul r A)) =
        finSum (fun i => mul (neg (div (sub (x i) (y i)) (mul r A))) (score y i)) := by
      rw [show neg (finSum (fun i => mul (subVector x y i) (score y i))) =
          mul (neg one) (finSum (fun i => mul (subVector x y i) (score y i))) by real_grind,
        mul_assoc, mul_comm (finSum _), ← mul_assoc, ← finSum_smul]
      congr 1; funext i; unfold subVector; rw [div_eq_mul_inverse]; real_grind
    have s3 : mul (finSum (fun _ : Fin d => one)) (inverse (mul r A)) =
        finSum (fun _ : Fin d => inverse (mul r A)) := by
      rw [mul_comm, ← finSum_smul]; congr 1; funext _; exact mul_one _
    have s4 : mul (neg (finSum (fun i => mul (subVector x y i) (subVector x y i))))
        (div (selection.ofRat 3) (mul r (mul A A))) =
        finSum (fun i => neg (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (mul r (mul A A)))) := by
      rw [show neg (finSum (fun i => mul (subVector x y i) (subVector x y i))) =
          mul (neg one) (finSum (fun i => mul (subVector x y i) (subVector x y i))) by real_grind,
        mul_assoc, mul_comm (finSum _), ← mul_assoc, ← finSum_smul]
      congr 1; funext i; unfold subVector; rw [div_eq_mul_inverse, div_eq_mul_inverse]; real_grind
    have subSum : ∀ {k : Nat} (u v : Fin k → Carrier),
        add (finSum u) (finSum (fun i => neg (v i))) = finSum (fun i => sub (u i) (v i)) := by
      intro k u v
      rw [← finSum_add]
      congr 1
    have expand : mul (add (finSum (fun i => mul (score x i) (subVector x y i)))
        (add (neg (finSum (fun i => mul (subVector x y i) (score y i)))) (finSum (fun _ : Fin d => one))))
        (inverse (mul r A)) =
      add (add (finSum (fun i => mul (score x i) (div (sub (x i) (y i)) (mul r A))))
               (finSum (fun i => mul (neg (div (sub (x i) (y i)) (mul r A))) (score y i))))
          (finSum (fun _ : Fin d => inverse (mul r A))) := by
      rw [add_mul, add_mul, s1, s2, s3]
      real_grind
    rw [expand, s4]
    have comb34 : add (finSum (fun _ : Fin d => inverse (mul r A)))
        (finSum (fun i => neg (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
          (mul r (mul A A))))) =
        finSum (fun i => sub (inverse (mul r A))
          (div (mul (selection.ofRat 3) (mul (sub (x i) (y i)) (sub (x i) (y i))))
            (mul r (mul A A)))) := subSum _ _
    rw [show ∀ a1 a2 a3 a4 a5 : Carrier,
        add (add a1 (add (add a2 a3) a4)) a5 = add (add a1 a2) (add a3 (add a4 a5))
      from fun _ _ _ _ _ => by real_grind, comb34]
  rw [valEq] at combined
  refine combined.congr fun t => ?_
  have expComb : mul (exp (neg (mul (mul c c) (mul t t))))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))) =
      exp (neg (mul A (mul t t))) := by
    have half2 : half (mul (selection.ofRat 2) (mul t t)) = mul t t := by
      have h2 : selection.ofRat 2 = add one one := by
        rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
      have hh := add_half (mul (selection.ofRat 2) (mul t t))
      rw [h2] at hh ⊢; real_grind
    rw [half2, ← exp_add]
    congr 1; unfold A; real_grind
  have eqC2 : C2 = neg (finSum (fun i => mul (subVector x y i) (subVector x y i))) := by
    unfold C2 sqNorm; rw [dotVector_eq_finSum]
  rw [eqC2]
  unfold steinKernel rbfKernelPrec C0 C1
  dsimp only
  rw [dotVector_eq_finSum (score x) (subVector x y), dotVector_eq_finSum (subVector x y) (score y),
    dotVector_eq_finSum (score x) (fun i => mul (mul (mul (selection.ofRat 2) (mul t t)) (sub (x i) (y i)))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))),
    dotVector_eq_finSum (fun i => mul (neg (mul (mul (selection.ofRat 2) (mul t t)) (sub (x i) (y i))))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))) (score y)]
  have fA : finSum (fun i => mul (score x i) (mul (mul (mul (selection.ofRat 2) (mul t t)) (sub (x i) (y i)))
        (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))) =
      mul (mul (mul (selection.ofRat 2) (mul t t))
          (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
        (finSum (fun i => mul (score x i) (subVector x y i))) := by
    rw [← finSum_smul]; congr 1; funext i; unfold subVector; real_grind
  have fB : finSum (fun i => mul (mul (neg (mul (mul (selection.ofRat 2) (mul t t)) (sub (x i) (y i))))
        (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))) (score y i)) =
      mul (mul (mul (selection.ofRat 2) (mul t t))
          (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
        (neg (finSum (fun i => mul (subVector x y i) (score y i)))) := by
    let fac := mul (mul (selection.ofRat 2) (mul t t))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))
    change _ = mul fac (neg (finSum (fun i => mul (subVector x y i) (score y i))))
    rw [show neg (finSum (fun i => mul (subVector x y i) (score y i))) =
        mul (neg one) (finSum (fun i => mul (subVector x y i) (score y i))) by real_grind,
      ← mul_assoc fac, ← finSum_smul]
    congr 1; funext i; unfold fac subVector; real_grind
  have fC : finSum (fun i => mul (sub (mul (selection.ofRat 2) (mul t t))
        (mul (mul (mul (selection.ofRat 2) (mul t t)) (mul (selection.ofRat 2) (mul t t)))
          (mul (sub (x i) (y i)) (sub (x i) (y i)))))
        (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))) =
      add (mul (mul (mul (selection.ofRat 2) (mul t t))
            (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
          (finSum (fun _ : Fin d => one)))
        (mul (mul (mul (selection.ofRat 4) (mul (mul t t) (mul t t)))
            (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
          (neg (finSum (fun i => mul (subVector x y i) (subVector x y i))))) := by
    have h4 : selection.ofRat 4 = mul (selection.ofRat 2) (selection.ofRat 2) := by
      rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
    let fac1 := mul (mul (selection.ofRat 2) (mul t t))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))
    let fac2 := mul (mul (selection.ofRat 4) (mul (mul t t) (mul t t)))
      (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y)))))
    change _ = add (mul fac1 (finSum (fun _ : Fin d => one)))
      (mul fac2 (neg (finSum (fun i => mul (subVector x y i) (subVector x y i)))))
    rw [show neg (finSum (fun i => mul (subVector x y i) (subVector x y i))) =
        mul (neg one) (finSum (fun i => mul (subVector x y i) (subVector x y i))) by real_grind,
      ← mul_assoc fac2, ← finSum_smul, ← finSum_smul, ← finSum_add]
    congr 1; funext i; unfold fac1 fac2 subVector; rw [h4]; real_grind
  rw [fA, fB, fC]
  have eqAll : mul (exp (neg (mul (mul c c) (mul t t))))
      (add (add (mul (FiniteVector.dotVector (score x) (score y))
            (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
          (mul (mul (mul (selection.ofRat 2) (mul t t))
              (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
            (finSum (fun i => mul (score x i) (subVector x y i)))))
        (add (mul (mul (mul (selection.ofRat 2) (mul t t))
              (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
            (neg (finSum (fun i => mul (subVector x y i) (score y i)))))
          (add (mul (mul (mul (selection.ofRat 2) (mul t t))
                (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
              (finSum (fun _ : Fin d => one)))
            (mul (mul (mul (selection.ofRat 4) (mul (mul t t) (mul t t)))
                (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t))) (sqNorm (subVector x y))))))
              (neg (finSum (fun i => mul (subVector x y i) (subVector x y i)))))))) =
      add (add (mul (FiniteVector.dotVector (score x) (score y)) (exp (neg (mul A (mul t t)))))
          (mul (add (finSum (fun i => mul (score x i) (subVector x y i)))
              (add (neg (finSum (fun i => mul (subVector x y i) (score y i)))) (finSum (fun _ : Fin d => one))))
            (mul (selection.ofRat 2) (mul (mul t t) (exp (neg (mul A (mul t t))))))))
        (mul (neg (finSum (fun i => mul (subVector x y i) (subVector x y i))))
          (mul (selection.ofRat 4) (mul (mul (mul t t) (mul t t)) (exp (neg (mul A (mul t t))))))) := by
    rw [← expComb]
    real_grind
  rw [eqAll]
  real_grind

/-- Finite-sample V-statistic non-negativity for the IMQ Stein kernel
`k_c(x, y) = (c² + ‖x - y‖²)^(-1/2)` (`c > 0`). -/
@[trust_claim] theorem imq_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier)) {c : Carrier} (hc : lt zero c)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (steinKernel score (imqKernel d c hc)) xs) := by
  have listSumInt : ∀ {β : Type} (l : List β) (F : β → Carrier → Carrier) (V : β → Carrier),
      (∀ b, b ∈ l → HasRealIntegral volume (F b) (V b)) →
      HasRealIntegral volume (fun t => additiveLaws.listSum (l.map fun b => F b t))
        (additiveLaws.listSum (l.map V)) := by
    intro β l F V hF
    induction l with
    | nil =>
        refine HasRealIntegral.of_lintegral_ofReal (MeasurableMap.constant borel borel zero)
          (fun _ => le_refl zero) (le_refl zero) ?_
        show lintegral volume (fun _ => ENNReal.ofReal zero) = ENNReal.ofReal zero
        rw [ENNReal.ofReal_zero, lintegral_zero]
    | cons a t ih =>
        exact (hF a (List.mem_cons_self ..)).add (ih fun b hb => hF b (List.mem_cons_of_mem _ hb))
  have vInt : HasRealIntegral volume
      (fun t => mul (inverse (sqrt (NNReal.ofReal pi)).val)
        (mul (exp (neg (mul (mul c c) (mul t t))))
          (vStatSum n (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t)))) xs)))
      (vStatSum n (steinKernel score (imqKernel d c hc)) xs) := by
    have raw : HasRealIntegral volume
        (fun t => additiveLaws.listSum ((List.finRange n).map fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            mul (inverse (sqrt (NNReal.ofReal pi)).val)
              (mul (exp (neg (mul (mul c c) (mul t t))))
                (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))))))
        (vStatSum n (steinKernel score (imqKernel d c hc)) xs) := by
      unfold vStatSum
      refine listSumInt (List.finRange n) _ _ fun i _ => ?_
      exact listSumInt (List.finRange n) _ _ fun j _ => imq_steinKernel_mixture_rep score hc (xs i) (xs j)
    refine raw.congr fun t => ?_
    have pullOut : ∀ {β : Type} (l : List β) (k : Carrier) (f : β → Carrier),
        additiveLaws.listSum (l.map fun b => mul k (f b)) = mul k (additiveLaws.listSum (l.map f)) := by
      intro β l k f
      induction l with
      | nil => exact (mul_zero k).symm
      | cons a rest ih =>
          show add (mul k (f a)) (additiveLaws.listSum (rest.map fun b => mul k (f b))) =
            mul k (add (f a) (additiveLaws.listSum (rest.map f)))
          rw [ih, mul_add]
    unfold vStatSum
    have eq1 : ∀ i : Fin n,
        additiveLaws.listSum ((List.finRange n).map fun j =>
          mul (inverse (sqrt (NNReal.ofReal pi)).val)
            (mul (exp (neg (mul (mul c c) (mul t t))))
              (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j)))) =
        mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (exp (neg (mul (mul c c) (mul t t)))))
          (additiveLaws.listSum ((List.finRange n).map fun j =>
            steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))) := by
      intro i
      rw [← pullOut]
      congr 1; apply List.map_congr_left; intro j _; exact (mul_assoc _ _ _).symm
    have eq2 : (List.finRange n).map (fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            mul (inverse (sqrt (NNReal.ofReal pi)).val)
              (mul (exp (neg (mul (mul c c) (mul t t))))
                (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))))) =
        (List.finRange n).map (fun i =>
          mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (exp (neg (mul (mul c c) (mul t t)))))
            (additiveLaws.listSum ((List.finRange n).map fun j =>
              steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j)))) :=
      List.map_congr_left fun i _ => eq1 i
    rw [eq2, pullOut, mul_assoc]
  have nonnegSum : le zero (vStatSum n (steinKernel score (imqKernel d c hc)) xs) := by
    refine vInt.value_nonnegative fun t => ?_
    have sqrtPiPos : lt zero (sqrt (NNReal.ofReal pi)).val := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal pi))
      rw [NNReal.toReal_ofReal pi_positive.1]; exact pi_positive)
    have aNonneg : le zero (mul (selection.ofRat 2) (mul t t)) :=
      mul_nonnegative (le_of_lt ofRat_two_positive) (mul_self_nonnegative t)
    have vNonneg := rbfPrec_vStatistic_nonneg score aNonneg n xs
    have vSumNonneg : le zero (vStatSum n (steinKernel score (rbfKernelPrec d (mul (selection.ofRat 2) (mul t t)))) xs) := by
      cases n with
      | zero => exact le_refl zero
      | succ k =>
          have hnn : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          have denPos : lt zero (selection.ofRat (((k + 1) * (k + 1) : Nat) : Rat)) := by
            rw [← ofRat_zero]; exact (ofRat_lt_iff 0 (((k + 1) * (k + 1) : Nat) : Rat)).mpr (by exact_mod_cast hnn)
          have sc := mul_le_mul_nonnegative_left vNonneg (le_of_lt denPos)
          unfold vStatistic at sc
          rw [mul_zero, mul_div_cancel _ (nonzero_of_positive denPos)] at sc
          exact sc
    exact mul_nonnegative (le_of_lt (inverse_of_positive_positive sqrtPiPos))
      (mul_nonnegative (le_of_lt (exp_positive _)) vSumNonneg)
  unfold vStatistic
  exact div_nonnegative nonnegSum (by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg)

/-- Population KSD² non-negativity for the RBF Stein kernel at any precision `a > 0`. -/
@[trust_claim] theorem rbfPrec_ksd_nonneg {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (qSF : Measure.SFinite q)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    {a : Carrier} (ha : lt zero a)
    {μ : (Fin d → Carrier) → (Fin d → Carrier)} {ksdVal : Carrier}
    (featMean : ∀ w i, HasRealIntegral q
      (fun x => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
        (rbfSteinFeature score a w x i)) (μ w i))
    (jointMeas : MeasurableMap
      (Space.product (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel))
        (Space.pi fun _ : Fin d => borel)) borel
      (fun p => FiniteVector.dotVector
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a p.2 p.1.1 i))
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a p.2 p.1.2 i))))
    (jointFinite : ENNReal.Finite (lintegral
      (Measure.prod (Measure.prod q q qSF) (volumePi d) (volumePiSFinite d))
      (fun p => ENNReal.ofReal (abs (FiniteVector.dotVector
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a p.2 p.1.1 i))
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
          (rbfSteinFeature score a p.2 p.1.2 i)))))))
    (meanSqMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel (fun w => sqNorm (μ w)))
    (ksdInt : HasRealIntegral (Measure.prod q q qSF)
      (fun xy => steinKernel score (rbfKernelPrec d a) xy.1 xy.2) ksdVal) :
    le zero ksdVal :=
  ksd_nonneg_of_integral_features qSF (volumePiSFinite d)
    (g := fun w x i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm a) d))).val)
      (rbfSteinFeature score a w x i))
    (μ := μ)
    (rbf_steinKernel_integral_rep score ha)
    featMean jointMeas jointFinite meanSqMeas ksdInt

/-- Population KSD² non-negativity for the RBF Stein kernel with bandwidth `σ > 0`. -/
@[trust_claim] theorem rbf_ksd_nonneg {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (qSF : Measure.SFinite q)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    {σ : Carrier} (hσ : lt zero σ)
    {μ : (Fin d → Carrier) → (Fin d → Carrier)} {ksdVal : Carrier}
    (featMean : ∀ w i, HasRealIntegral q
      (fun x => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm (inverse (mul σ σ))) d))).val)
        (rbfSteinFeature score (inverse (mul σ σ)) w x i)) (μ w i))
    (jointMeas : MeasurableMap
      (Space.product (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel))
        (Space.pi fun _ : Fin d => borel)) borel
      (fun p => FiniteVector.dotVector
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm (inverse (mul σ σ))) d))).val)
          (rbfSteinFeature score (inverse (mul σ σ)) p.2 p.1.1 i))
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm (inverse (mul σ σ))) d))).val)
          (rbfSteinFeature score (inverse (mul σ σ)) p.2 p.1.2 i))))
    (jointFinite : ENNReal.Finite (lintegral
      (Measure.prod (Measure.prod q q qSF) (volumePi d) (volumePiSFinite d))
      (fun p => ENNReal.ofReal (abs (FiniteVector.dotVector
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm (inverse (mul σ σ))) d))).val)
          (rbfSteinFeature score (inverse (mul σ σ)) p.2 p.1.1 i))
        (fun i => mul (inverse (sqrt (NNReal.ofReal (powNat (rbfConvNorm (inverse (mul σ σ))) d))).val)
          (rbfSteinFeature score (inverse (mul σ σ)) p.2 p.1.2 i)))))))
    (meanSqMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel (fun w => sqNorm (μ w)))
    (ksdInt : HasRealIntegral (Measure.prod q q qSF)
      (fun xy => steinKernel score (rbfKernel d σ) xy.1 xy.2) ksdVal) :
    le zero ksdVal :=
  rbfPrec_ksd_nonneg qSF (inverse_of_positive_positive (mul_positive hσ hσ))
    featMean jointMeas jointFinite meanSqMeas ksdInt

/-- Exact unbiasedness of the KSD² U-statistic on `n ≥ 2` i.i.d. draws from `q`. -/
@[trust_claim] theorem ksd_uStatistic_unbiased {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (hProb : Measure.IsProbability q)
    {n : Nat} (hn : 2 ≤ n)
    {score : (Fin d → Carrier) → (Fin d → Carrier)} {K : DiffKernel d} {ksdVal : Carrier}
    (pairInt : HasRealIntegral (Measure.prod q q (Measure.SFinite.ofFinite hProb.to_finite))
      (fun xy => steinKernel score K xy.1 xy.2) ksdVal) :
    HasRealIntegral (Exchangeable.power q (Measure.SFinite.ofFinite hProb.to_finite) n)
      (uStatistic n (steinKernel score K)) ksdVal :=
  uStatistic_unbiased hProb hn pairInt

/-- Under the null `q = p`, the KSD² U-statistic has exact expectation zero. -/
@[trust_claim] theorem ksd_uStatistic_null_zero {d : Nat}
    {p : Measure (Space.pi fun _ : Fin d => borel)} (hProb : Measure.IsProbability p)
    {n : Nat} (hn : 2 ≤ n)
    {score : (Fin d → Carrier) → (Fin d → Carrier)} {K : DiffKernel d}
    (meas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => steinKernel score K xy.1 xy.2))
    (sizeFinite : ENNReal.Finite (lintegral
      (Measure.prod p p (Measure.SFinite.ofFinite hProb.to_finite))
      (fun xy => ENNReal.ofReal (abs (steinKernel score K xy.1 xy.2)))))
    (sliceZero : p.AE fun x =>
      HasRealIntegral p (steinOp score (steinSliceField score K x) (steinSliceFieldDeriv score K x)) zero) :
    HasRealIntegral (Exchangeable.power p (Measure.SFinite.ofFinite hProb.to_finite) n)
      (uStatistic n (steinKernel score K)) zero :=
  ksd_uStatistic_unbiased hProb hn
    (steinKernel_integral_zero (Measure.SFinite.ofFinite hProb.to_finite) meas sizeFinite sliceZero)

end

end Probability.Inference.Stein
