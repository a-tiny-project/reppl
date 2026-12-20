module

public import Probability.Inference.Stein.Kernel
import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Exchangeable
open Probability.Analysis
open Probability.Analysis.Gaussian
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous

public section

/-- Embed a scalar `u : Carrier` as a 1D vector `Fin 1 → Carrier`. -/
@[expose] def vec1 (u : Carrier) : Fin 1 → Carrier := fun _ => u

/-- Directional (sliced) Stein operator along score direction `r` and projection
direction `g` (Gong et al. 2021):
`(𝒯_p^{r, g} φ)(x) = ⟨s_p(x), r⟩ φ(⟨g, x⟩) + ⟨r, g⟩ φ'(⟨g, x⟩)`. -/
@[expose] noncomputable def slicedSteinOp {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (φ φ' : Carrier → Carrier) (x : Fin d → Carrier) : Carrier :=
  add (mul (FiniteVector.dotVector (score x) r) (φ (FiniteVector.dotVector g x)))
      (mul (FiniteVector.dotVector r g) (φ' (FiniteVector.dotVector g x)))

/-- Partial derivative of `z ↦ ⟨g, z⟩` along coordinate `i` equals `g i`. -/
@[trust_claim] theorem hasPartialDerivative_dotVector_right :
    {d : Nat} → (g x : Fin d → Carrier) → (i : Fin d) →
    HasPartialDerivative (fun z => FiniteVector.dotVector g z) x i (g i)
  | 0, _, _, i => i.elim0
  | d + 1, g, x, i => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · unfold HasPartialDerivative
        have eqFun : (fun t => FiniteVector.dotVector g (updateCoord x (Fin.last d) t)) =
            fun t => add (FiniteVector.dotVector (fun j : Fin d => g j.castSucc) (fun j : Fin d => x j.castSucc))
              (mul (g (Fin.last d)) t) := by
          funext t
          show add (FiniteVector.dotVector (fun j : Fin d => g j.castSucc)
                (fun j : Fin d => updateCoord x (Fin.last d) t j.castSucc))
              (mul (g (Fin.last d)) (updateCoord x (Fin.last d) t (Fin.last d))) = _
          rw [updateCoord_self]
          congr 1; congr 1; funext j
          exact updateCoord_ne x (Fin.ne_of_lt (Fin.castSucc_lt_last j)) t
        rw [eqFun]
        have hd := hasDerivative_add
          (hasDerivative_const (FiniteVector.dotVector (fun j : Fin d => g j.castSucc) (fun j : Fin d => x j.castSucc)) (x (Fin.last d)))
          (hasDerivative_smul (g (Fin.last d)) (hasDerivative_identity (x (Fin.last d))))
        rwa [mul_one, zero_add] at hd
      · unfold HasPartialDerivative
        have eqFun : (fun t => FiniteVector.dotVector g (updateCoord x i'.castSucc t)) =
            fun t => add (FiniteVector.dotVector (fun j : Fin d => g j.castSucc)
                (updateCoord (fun j : Fin d => x j.castSucc) i' t))
              (mul (g (Fin.last d)) (x (Fin.last d))) := by
          funext t
          show add (FiniteVector.dotVector (fun j : Fin d => g j.castSucc)
                (fun j : Fin d => updateCoord x i'.castSucc t j.castSucc))
              (mul (g (Fin.last d)) (updateCoord x i'.castSucc t (Fin.last d))) = _
          have hneLast : Fin.last d ≠ i'.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i')
          rw [updateCoord_ne x hneLast t]
          congr 1; congr 1; funext j
          by_cases hji : j = i'
          · subst hji; rw [updateCoord_self, updateCoord_self]
          · have hneCast : j.castSucc ≠ i'.castSucc := fun eq => hji (Fin.castSucc_inj.mp eq)
            rw [updateCoord_ne _ hneCast, updateCoord_ne _ hji]
        rw [eqFun]
        have ih := hasPartialDerivative_dotVector_right (fun j : Fin d => g j.castSucc)
          (fun j : Fin d => x j.castSucc) i'
        have hd := hasDerivative_add ih (hasDerivative_const (mul (g (Fin.last d)) (x (Fin.last d))) (x i'.castSucc))
        rwa [add_zero] at hd

/-- The sliced Stein operator is literally the multivariate Stein operator
applied to the rank-1 test field `Φ(x)_i = r_i φ(⟨g, x⟩)`. -/
@[trust_claim] theorem slicedSteinOp_eq_steinOp {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (φ φ' : Carrier → Carrier) (x : Fin d → Carrier) :
    slicedSteinOp score r g φ φ' x =
      steinOp score
        (fun z i => mul (r i) (φ (FiniteVector.dotVector g z)))
        (fun z i => mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g z))) x := by
  unfold slicedSteinOp steinOp
  rw [dotVector_eq_finSum (score x) r, dotVector_eq_finSum r g,
    dotVector_eq_finSum (score x)]
  congr 1
  · rw [mul_comm, ← finSum_smul]
    congr 1; funext i; real_grind
  · rw [mul_comm, ← finSum_smul]
    congr 1; funext i; real_grind

/-- Multivariate unnormalized sliced Stein identity, derived directly from
`stein_identity` on the projected vector field `Φ(x) = r · φ(⟨g, x⟩)`. -/
@[trust_claim] theorem slicedStein_identity {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {φ φ' : Carrier → Carrier}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel pTilde)
    (logDiff : ∀ x i, HasPartialDerivative (fun y => logIntegral (pTilde y)) x i (score x i))
    (φDiff : ∀ u, HasDerivative φ u (φ' u))
    (coordOpMeas : ∀ i, MeasurableMap (Space.pi fun _ : Fin d => borel) borel
      (fun x => add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
        (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x)))))
    (coordDerivCont : ∀ x i, Approaches
      (fun h => mul (pTilde (updateCoord x i (add (x i) h)))
        (add (mul (score (updateCoord x i (add (x i) h)) i)
            (mul (r i) (φ (FiniteVector.dotVector g (updateCoord x i (add (x i) h))))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g (updateCoord x i (add (x i) h)))))))
      (mul (pTilde x)
        (add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x))))))
    (coordSizeFinite : ∀ i, ENNReal.Finite (lintegral (volumePi d) (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x)
        (add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x)))))))))
    (coordDecay : ∀ x i, VanishesAtInfinity (fun t =>
      mul (pTilde (updateCoord x i t)) (mul (r i) (φ (FiniteVector.dotVector g (updateCoord x i t)))))) :
    HasRealIntegral ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x)))
      (slicedSteinOp score r g φ φ') zero := by
  have hPhiDiff : ∀ x i,
      HasPartialDerivative (fun z => mul (r i) (φ (FiniteVector.dotVector g z))) x i
        (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x))) := by
    intro x i
    unfold HasPartialDerivative
    have comp := hasDerivative_comp (outer := φ) (inner := fun t => FiniteVector.dotVector g (updateCoord x i t))
      (by rw [updateCoord_id]; exact φDiff (FiniteVector.dotVector g x))
      (hasPartialDerivative_dotVector_right g x i)
    have scaled := hasDerivative_smul (r i) comp
    have eqVal : mul (r i) (mul (φ' (FiniteVector.dotVector g x)) (g i)) =
        mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x)) := by real_grind
    rwa [eqVal] at scaled
  have base := stein_identity pPos pMeas logDiff hPhiDiff coordOpMeas coordDerivCont coordSizeFinite coordDecay
  exact base.congr fun x => (slicedSteinOp_eq_steinOp score r g φ φ' x).symm

/-- Multivariate normalized sliced Stein identity: for `p = normalize (p̃ · λ_d)`,
`E_{X ~ p}[(𝒯_p^{r, g} φ)(X)] = 0`. -/
@[trust_claim] theorem slicedStein_identity_normalized {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {φ φ' : Carrier → Carrier}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel pTilde)
    (norm : Measure.IsNormalizable ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x))))
    (logDiff : ∀ x i, HasPartialDerivative (fun y => logIntegral (pTilde y)) x i (score x i))
    (φDiff : ∀ u, HasDerivative φ u (φ' u))
    (coordOpMeas : ∀ i, MeasurableMap (Space.pi fun _ : Fin d => borel) borel
      (fun x => add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
        (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x)))))
    (coordDerivCont : ∀ x i, Approaches
      (fun h => mul (pTilde (updateCoord x i (add (x i) h)))
        (add (mul (score (updateCoord x i (add (x i) h)) i)
            (mul (r i) (φ (FiniteVector.dotVector g (updateCoord x i (add (x i) h))))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g (updateCoord x i (add (x i) h)))))))
      (mul (pTilde x)
        (add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x))))))
    (coordSizeFinite : ∀ i, ENNReal.Finite (lintegral (volumePi d) (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x)
        (add (mul (score x i) (mul (r i) (φ (FiniteVector.dotVector g x))))
          (mul (mul (r i) (g i)) (φ' (FiniteVector.dotVector g x)))))))))
    (coordDecay : ∀ x i, VanishesAtInfinity (fun t =>
      mul (pTilde (updateCoord x i t)) (mul (r i) (φ (FiniteVector.dotVector g (updateCoord x i t)))))) :
    HasRealIntegral (Measure.normalize ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x))) norm)
      (slicedSteinOp score r g φ φ') zero :=
  hasRealIntegral_normalize_zero norm
    (slicedStein_identity r g pPos pMeas logDiff φDiff coordOpMeas coordDerivCont coordSizeFinite coordDecay)

/-- Single-slice Stein kernel along directions `(r, g)` with 1D base kernel `K1`:
`h_{p, r, g}(x, y) = s_r(x) s_r(y) k_1(⟨g,x⟩, ⟨g,y⟩) + ⟨r,g⟩ s_r(x) ∂_2 k_1 + ⟨r,g⟩ ∂_1 k_1 s_r(y) + ⟨r,g⟩² ∂²_{1,2} k_1`. -/
@[expose] noncomputable def slicedSteinKernel {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x y : Fin d → Carrier) : Carrier :=
  let u := vec1 (FiniteVector.dotVector g x)
  let v := vec1 (FiniteVector.dotVector g y)
  let sx := FiniteVector.dotVector (score x) r
  let sy := FiniteVector.dotVector (score y) r
  let γ := FiniteVector.dotVector r g
  add (add (mul (mul sx sy) (K1.k u v))
           (mul (mul γ sx) (K1.gradY u v 0)))
      (add (mul (mul γ (K1.gradX u v 0)) sy)
           (mul (mul γ γ) (K1.mixedDiag u v 0)))

/-- The sliced Stein kernel is symmetric: `h_{p, r, g}(x, y) = h_{p, r, g}(y, x)`. -/
@[trust_claim] theorem slicedSteinKernel_symm {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x y : Fin d → Carrier) :
    slicedSteinKernel score r g K1 x y = slicedSteinKernel score r g K1 y x := by
  unfold slicedSteinKernel
  dsimp only
  rw [K1.symm (vec1 (FiniteVector.dotVector g x)) (vec1 (FiniteVector.dotVector g y)),
    K1.gradY_eq_gradX_swap (vec1 (FiniteVector.dotVector g x)) (vec1 (FiniteVector.dotVector g y)) 0,
    K1.gradY_eq_gradX_swap (vec1 (FiniteVector.dotVector g y)) (vec1 (FiniteVector.dotVector g x)) 0,
    K1.mixedDiag_symm (vec1 (FiniteVector.dotVector g x)) (vec1 (FiniteVector.dotVector g y)) 0]
  real_grind

/-- In dimension `d = 1` with `r = g = 1`, the sliced Stein kernel coincides
identically with the full Stein kernel. -/
@[trust_claim] theorem slicedSteinKernel_eq_steinKernel_1D
    (score : (Fin 1 → Carrier) → (Fin 1 → Carrier)) (K1 : DiffKernel 1)
    (x y : Fin 1 → Carrier) :
    slicedSteinKernel score (fun _ => one) (fun _ => one) K1 x y =
      steinKernel score K1 x y := by
  have vec1_eq : ∀ z : Fin 1 → Carrier, vec1 (FiniteVector.dotVector (fun _ : Fin 1 => one) z) = z := by
    intro z
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    show add zero (mul one (z 0)) = z 0
    rw [zero_add, one_mul]
  have dotOne : ∀ z : Fin 1 → Carrier, FiniteVector.dotVector z (fun _ : Fin 1 => one) = z 0 := fun z => by
    show add zero (mul (z 0) one) = z 0
    rw [zero_add, mul_one]
  have dot11 : FiniteVector.dotVector (fun _ : Fin 1 => one) (fun _ : Fin 1 => one) = one := by
    show add zero (mul one one) = one
    rw [zero_add, mul_one]
  unfold slicedSteinKernel steinKernel
  dsimp only
  rw [vec1_eq x, vec1_eq y, dotOne (score x), dotOne (score y), dot11]
  show add (add (mul (mul (score x 0) (score y 0)) (K1.k x y))
      (mul (mul one (score x 0)) (K1.gradY x y 0)))
      (add (mul (mul one (K1.gradX x y 0)) (score y 0))
        (mul (mul one one) (K1.mixedDiag x y 0))) =
    add (add (mul (add zero (mul (score x 0) (score y 0))) (K1.k x y))
      (add zero (mul (score x 0) (K1.gradY x y 0))))
      (add (add zero (mul (K1.gradX x y 0) (score y 0)))
        (add zero (K1.mixedDiag x y 0)))
  real_grind

/-- Scalar test function `ψ_x(u) = ⟨s(x), r⟩ k_1(⟨g, x⟩, u) + ⟨r, g⟩ ∂_1 k_1(⟨g, x⟩, u)`
for the right-argument sliced Stein representation. -/
@[expose] noncomputable def slicedSteinSlice {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x : Fin d → Carrier) (u : Carrier) : Carrier :=
  add (mul (FiniteVector.dotVector (score x) r) (K1.k (vec1 (FiniteVector.dotVector g x)) (vec1 u)))
      (mul (FiniteVector.dotVector r g) (K1.gradX (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0))

/-- Derivative of `slicedSteinSlice` with respect to `u`. -/
@[expose] noncomputable def slicedSteinSliceDeriv {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x : Fin d → Carrier) (u : Carrier) : Carrier :=
  add (mul (FiniteVector.dotVector (score x) r) (K1.gradY (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0))
      (mul (FiniteVector.dotVector r g) (K1.mixedDiag (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0))

/-- `slicedSteinSliceDeriv` is the exact derivative of `slicedSteinSlice`. -/
@[trust_claim] theorem slicedSteinSlice_hasDerivative {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x : Fin d → Carrier) (u : Carrier) :
    HasDerivative (slicedSteinSlice score r g K1 x) u (slicedSteinSliceDeriv score r g K1 x u) := by
  have updVec1 : ∀ t : Carrier, updateCoord (vec1 u) 0 t = vec1 t := fun t => by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    exact updateCoord_self (vec1 u) 0 t
  have dK : HasDerivative (fun t => K1.k (vec1 (FiniteVector.dotVector g x)) (vec1 t)) u
      (K1.gradY (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0) := by
    have h := K1.gradY_spec (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0
    unfold HasPartialDerivative at h
    have eqF : (fun t => K1.k (vec1 (FiniteVector.dotVector g x)) (updateCoord (vec1 u) 0 t)) =
        fun t => K1.k (vec1 (FiniteVector.dotVector g x)) (vec1 t) :=
      funext fun t => congrArg (K1.k _) (updVec1 t)
    rwa [eqF] at h
  have dGX : HasDerivative (fun t => K1.gradX (vec1 (FiniteVector.dotVector g x)) (vec1 t) 0) u
      (K1.mixedDiag (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0) := by
    have h := K1.mixedDiag_spec_y (vec1 (FiniteVector.dotVector g x)) (vec1 u) 0
    unfold HasPartialDerivative at h
    have eqF : (fun t => K1.gradX (vec1 (FiniteVector.dotVector g x)) (updateCoord (vec1 u) 0 t) 0) =
        fun t => K1.gradX (vec1 (FiniteVector.dotVector g x)) (vec1 t) 0 :=
      funext fun t => congrArg (fun z => K1.gradX _ z 0) (updVec1 t)
    rwa [eqF] at h
  exact hasDerivative_add
    (hasDerivative_smul (FiniteVector.dotVector (score x) r) dK)
    (hasDerivative_smul (FiniteVector.dotVector r g) dGX)

/-- Applying the sliced Stein operator in `y` to `slicedSteinSlice` recovers
`slicedSteinKernel`. -/
@[trust_claim] theorem slicedSteinKernel_eq_slicedSteinOp_right {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (K1 : DiffKernel 1) (x y : Fin d → Carrier) :
    slicedSteinKernel score r g K1 x y =
      slicedSteinOp score r g (slicedSteinSlice score r g K1 x)
        (slicedSteinSliceDeriv score r g K1 x) y := by
  unfold slicedSteinKernel slicedSteinOp slicedSteinSlice slicedSteinSliceDeriv
  dsimp only
  real_grind

/-- Zero expectation of the sliced Stein kernel under `q ⊗ p` whenever each
`x`-slice satisfies the sliced Stein identity for `p`. -/
@[trust_claim] theorem slicedSteinKernel_integral_right_zero {d : Nat}
    {q p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {K1 : DiffKernel 1}
    (meas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => slicedSteinKernel score r g K1 xy.1 xy.2))
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod q p pFinite)
      (fun xy => ENNReal.ofReal (abs (slicedSteinKernel score r g K1 xy.1 xy.2)))))
    (sliceZero : q.AE fun x =>
      HasRealIntegral p (slicedSteinOp score r g (slicedSteinSlice score r g K1 x)
        (slicedSteinSliceDeriv score r g K1 x)) zero) :
    HasRealIntegral (Measure.prod q p pFinite)
      (fun xy => slicedSteinKernel score r g K1 xy.1 xy.2) zero := by
  refine hasRealIntegral_prod_zero q p pFinite meas sizeFinite ?_
  exact sliceZero.mono fun x hx =>
    hx.congr fun y => (slicedSteinKernel_eq_slicedSteinOp_right score r g K1 x y).symm

/-- Null calibration of the single-slice Stein kernel: `E_{X, Y ~ p}[h_{p, r, g}(X, Y)] = 0`. -/
@[trust_claim] theorem slicedSteinKernel_integral_zero {d : Nat}
    {p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {K1 : DiffKernel 1}
    (meas : MeasurableMap
      (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel
      (fun xy => slicedSteinKernel score r g K1 xy.1 xy.2))
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod p p pFinite)
      (fun xy => ENNReal.ofReal (abs (slicedSteinKernel score r g K1 xy.1 xy.2)))))
    (sliceZero : p.AE fun x =>
      HasRealIntegral p (slicedSteinOp score r g (slicedSteinSlice score r g K1 x)
        (slicedSteinSliceDeriv score r g K1 x)) zero) :
    HasRealIntegral (Measure.prod p p pFinite)
      (fun xy => slicedSteinKernel score r g K1 xy.1 xy.2) zero :=
  slicedSteinKernel_integral_right_zero pFinite r g meas sizeFinite sliceZero

/-- Scalar Gaussian-convolution feature for the 1D RBF sliced Stein kernel:
`ψ_a(w, x) = Z_a^(-1/2) (⟨s(x), r⟩ - 2 a ⟨r, g⟩ (⟨g, x⟩ - w)) exp(-a (⟨g, x⟩ - w)²)`. -/
@[expose] noncomputable def slicedRbfFeature {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) (a w : Carrier) (x : Fin d → Carrier) : Carrier :=
  let u := FiniteVector.dotVector g x
  let sx := FiniteVector.dotVector (score x) r
  let γ := FiniteVector.dotVector r g
  mul (inverse (sqrt (NNReal.ofReal (rbfConvNorm a))).val)
    (mul (sub sx (mul (mul (mul (selection.ofRat 2) a) γ) (sub u w)))
      (exp (neg (mul a (mul (sub u w) (sub u w))))))

/-- Exact 1D Gaussian-convolution integral feature representation of the RBF
sliced Stein kernel for any precision `a > 0` and any slice directions `(r, g)`. -/
@[trust_claim] theorem slicedRbf_integral_rep {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) {a : Carrier} (ha : lt zero a)
    (x y : Fin d → Carrier) :
    HasRealIntegral volume
      (fun w => FiniteVector.dotVector (vec1 (slicedRbfFeature score r g a w x))
        (vec1 (slicedRbfFeature score r g a w y)))
      (slicedSteinKernel score r g (rbfKernelPrec 1 a) x y) := by
  let u := FiniteVector.dotVector g x
  let v := FiniteVector.dotVector g y
  let sx := FiniteVector.dotVector (score x) r
  let sy := FiniteVector.dotVector (score y) r
  let γ := FiniteVector.dotVector r g
  let Z := rbfConvNorm a
  have ZPos : lt zero Z :=
    sqrt_positive (NNReal.ofReal (div pi (mul (selection.ofRat 2) a))) (by
      change lt zero (NNReal.toReal (NNReal.ofReal _))
      have hp := div_positive pi_positive (mul_positive ofRat_two_positive ha)
      rw [NNReal.toReal_ofReal hp.1]; exact hp)
  have ZNe : Z ≠ zero := nonzero_of_positive ZPos
  have rZPos : lt zero (sqrt (NNReal.ofReal Z)).val :=
    sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal Z))
      rw [NNReal.toReal_ofReal ZPos.1]; exact ZPos)
  have invZSq : mul (inverse (sqrt (NNReal.ofReal Z)).val) (inverse (sqrt (NNReal.ofReal Z)).val) =
      inverse Z := by
    have rSq : mul (sqrt (NNReal.ofReal Z)).val (sqrt (NNReal.ofReal Z)).val = Z := by
      have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal Z))
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal ZPos.1] at h
      exact h
    rw [← inverse_mul (nonzero_of_positive rZPos) (nonzero_of_positive rZPos), rSq]
  have k1Eq : (rbfKernelPrec 1 a).k (vec1 u) (vec1 v) =
      exp (neg (mul (half a) (mul (sub u v) (sub u v)))) := by
    unfold rbfKernelPrec sqNorm
    show exp (neg (mul (half a) (add zero (mul (sub u v) (sub u v))))) = _
    rw [zero_add]
  have gXEq : (rbfKernelPrec 1 a).gradX (vec1 u) (vec1 v) 0 =
      mul (neg (mul a (sub u v))) (exp (neg (mul (half a) (mul (sub u v) (sub u v))))) := by
    unfold rbfKernelPrec sqNorm
    show mul (neg (mul a (sub u v))) (exp (neg (mul (half a) (add zero (mul (sub u v) (sub u v)))))) = _
    rw [zero_add]
  have gYEq : (rbfKernelPrec 1 a).gradY (vec1 u) (vec1 v) 0 =
      mul (mul a (sub u v)) (exp (neg (mul (half a) (mul (sub u v) (sub u v))))) := by
    unfold rbfKernelPrec sqNorm
    show mul (mul a (sub u v)) (exp (neg (mul (half a) (add zero (mul (sub u v) (sub u v)))))) = _
    rw [zero_add]
  have mDEq : (rbfKernelPrec 1 a).mixedDiag (vec1 u) (vec1 v) 0 =
      mul (sub a (mul (mul a a) (mul (sub u v) (sub u v))))
        (exp (neg (mul (half a) (mul (sub u v) (sub u v))))) := by
    unfold rbfKernelPrec sqNorm
    show mul (sub a (mul (mul a a) (mul (sub u v) (sub u v))))
        (exp (neg (mul (half a) (add zero (mul (sub u v) (sub u v)))))) = _
    rw [zero_add]
  by_cases hγ : γ = zero
  · have base := (rbf_conv_1d_blocks ha u v zero zero).1.smul (mul (inverse Z) (mul sx sy))
    have valEq : mul (mul (inverse Z) (mul sx sy))
        (mul Z (exp (neg (mul (half a) (mul (sub u v) (sub u v)))))) =
        slicedSteinKernel score r g (rbfKernelPrec 1 a) x y := by
      unfold slicedSteinKernel
      dsimp only
      change mul (mul (inverse Z) (mul sx sy))
          (mul Z (exp (neg (mul (half a) (mul (sub u v) (sub u v)))))) =
        add (add (mul (mul sx sy) ((rbfKernelPrec 1 a).k (vec1 u) (vec1 v)))
                 (mul (mul γ sx) ((rbfKernelPrec 1 a).gradY (vec1 u) (vec1 v) 0)))
            (add (mul (mul γ ((rbfKernelPrec 1 a).gradX (vec1 u) (vec1 v) 0)) sy)
                 (mul (mul γ γ) ((rbfKernelPrec 1 a).mixedDiag (vec1 u) (vec1 v) 0)))
      have invZ : mul (inverse Z) Z = one := inverse_mul_cancel ZNe
      rw [hγ, k1Eq]
      real_grind
    rw [valEq] at base
    refine base.congr fun w => ?_
    show mul (mul (inverse Z) (mul sx sy))
        (mul (exp (neg (mul a (mul (sub u w) (sub u w)))))
             (exp (neg (mul a (mul (sub v w) (sub v w)))))) =
      add zero (mul (slicedRbfFeature score r g a w x) (slicedRbfFeature score r g a w y))
    unfold slicedRbfFeature
    dsimp only
    change _ = add zero
      (mul (mul (inverse (sqrt (NNReal.ofReal Z)).val)
              (mul (sub sx (mul (mul (mul (selection.ofRat 2) a) γ) (sub u w)))
                (exp (neg (mul a (mul (sub u w) (sub u w)))))))
           (mul (inverse (sqrt (NNReal.ofReal Z)).val)
              (mul (sub sy (mul (mul (mul (selection.ofRat 2) a) γ) (sub v w)))
                (exp (neg (mul a (mul (sub v w) (sub v w))))))))
    rw [hγ, ← invZSq]
    real_grind
  · have base := (rbf_conv_1d_blocks ha u v (div sx γ) (div sy γ)).2.smul
        (mul (inverse Z) (mul γ γ))
    have hCancelX : mul γ (div sx γ) = sx := mul_div_cancel sx hγ
    have hCancelY : mul γ (div sy γ) = sy := mul_div_cancel sy hγ
    have valEq : mul (mul (inverse Z) (mul γ γ))
        (mul Z (mul (add (add (mul (div sx γ) (div sy γ)) (mul (div sx γ) (mul a (sub u v))))
          (add (mul (neg (mul a (sub u v))) (div sy γ))
            (sub a (mul (mul a a) (mul (sub u v) (sub u v))))))
          (exp (neg (mul (half a) (mul (sub u v) (sub u v))))))) =
        slicedSteinKernel score r g (rbfKernelPrec 1 a) x y := by
      unfold slicedSteinKernel
      dsimp only
      change _ = add (add (mul (mul sx sy) ((rbfKernelPrec 1 a).k (vec1 u) (vec1 v)))
                 (mul (mul γ sx) ((rbfKernelPrec 1 a).gradY (vec1 u) (vec1 v) 0)))
            (add (mul (mul γ ((rbfKernelPrec 1 a).gradX (vec1 u) (vec1 v) 0)) sy)
                 (mul (mul γ γ) ((rbfKernelPrec 1 a).mixedDiag (vec1 u) (vec1 v) 0)))
      rw [k1Eq, gXEq, gYEq, mDEq]
      have zCanc : mul (mul (inverse Z) (mul γ γ)) (mul Z (mul (add (add (mul (div sx γ) (div sy γ))
            (mul (div sx γ) (mul a (sub u v))))
            (add (mul (neg (mul a (sub u v))) (div sy γ))
              (sub a (mul (mul a a) (mul (sub u v) (sub u v))))))
            (exp (neg (mul (half a) (mul (sub u v) (sub u v))))))) =
          mul (mul (mul γ γ) (add (add (mul (div sx γ) (div sy γ)) (mul (div sx γ) (mul a (sub u v))))
            (add (mul (neg (mul a (sub u v))) (div sy γ))
              (sub a (mul (mul a a) (mul (sub u v) (sub u v)))))))
            (exp (neg (mul (half a) (mul (sub u v) (sub u v))))) := by
        calc
          _ = mul (mul (inverse Z) Z) (mul (mul (mul γ γ)
                (add (add (mul (div sx γ) (div sy γ)) (mul (div sx γ) (mul a (sub u v))))
                  (add (mul (neg (mul a (sub u v))) (div sy γ))
                    (sub a (mul (mul a a) (mul (sub u v) (sub u v)))))))
                (exp (neg (mul (half a) (mul (sub u v) (sub u v)))))) := by real_grind
          _ = _ := by rw [inverse_mul_cancel ZNe, one_mul]
      rw [zCanc]
      have polyEq : mul (mul γ γ) (add (add (mul (div sx γ) (div sy γ)) (mul (div sx γ) (mul a (sub u v))))
            (add (mul (neg (mul a (sub u v))) (div sy γ))
              (sub a (mul (mul a a) (mul (sub u v) (sub u v)))))) =
          add (add (mul sx sy) (mul (mul γ sx) (mul a (sub u v))))
            (add (mul (mul γ (neg (mul a (sub u v)))) sy)
              (mul (mul γ γ) (sub a (mul (mul a a) (mul (sub u v) (sub u v)))))) := by
        have p1 : mul (mul γ γ) (mul (div sx γ) (div sy γ)) = mul sx sy := by
          calc
            mul (mul γ γ) (mul (div sx γ) (div sy γ))
                = mul (mul γ (div sx γ)) (mul γ (div sy γ)) := by real_grind
            _ = mul sx sy := by rw [hCancelX, hCancelY]
        have p2 : mul (mul γ γ) (mul (div sx γ) (mul a (sub u v))) =
            mul (mul γ sx) (mul a (sub u v)) := by
          calc
            mul (mul γ γ) (mul (div sx γ) (mul a (sub u v)))
                = mul (mul γ (mul γ (div sx γ))) (mul a (sub u v)) := by real_grind
            _ = mul (mul γ sx) (mul a (sub u v)) := by rw [hCancelX]
        have p3 : mul (mul γ γ) (mul (neg (mul a (sub u v))) (div sy γ)) =
            mul (mul γ (neg (mul a (sub u v)))) sy := by
          calc
            mul (mul γ γ) (mul (neg (mul a (sub u v))) (div sy γ))
                = mul (mul γ (neg (mul a (sub u v)))) (mul γ (div sy γ)) := by real_grind
            _ = mul (mul γ (neg (mul a (sub u v)))) sy := by rw [hCancelY]
        rw [mul_add, mul_add, mul_add, p1, p2, p3]
      rw [polyEq]
      real_grind
    rw [valEq] at base
    refine base.congr fun w => ?_
    show mul (mul (inverse Z) (mul γ γ))
        (mul (mul (sub (div sx γ) (mul (mul (selection.ofRat 2) a) (sub u w)))
               (exp (neg (mul a (mul (sub u w) (sub u w))))))
             (mul (sub (div sy γ) (mul (mul (selection.ofRat 2) a) (sub v w)))
               (exp (neg (mul a (mul (sub v w) (sub v w))))))) =
      add zero (mul (slicedRbfFeature score r g a w x) (slicedRbfFeature score r g a w y))
    unfold slicedRbfFeature
    dsimp only
    change _ = add zero
      (mul (mul (inverse (sqrt (NNReal.ofReal Z)).val)
              (mul (sub sx (mul (mul (mul (selection.ofRat 2) a) γ) (sub u w)))
                (exp (neg (mul a (mul (sub u w) (sub u w)))))))
           (mul (inverse (sqrt (NNReal.ofReal Z)).val)
              (mul (sub sy (mul (mul (mul (selection.ofRat 2) a) γ) (sub v w)))
                (exp (neg (mul a (mul (sub v w) (sub v w))))))))
    rw [zero_add, ← invZSq]
    have f1 : mul γ (sub (div sx γ) (mul (mul (selection.ofRat 2) a) (sub u w))) =
        sub sx (mul (mul (mul (selection.ofRat 2) a) γ) (sub u w)) := by
      rw [mul_sub, hCancelX]; real_grind
    have f2 : mul γ (sub (div sy γ) (mul (mul (selection.ofRat 2) a) (sub v w))) =
        sub sy (mul (mul (mul (selection.ofRat 2) a) γ) (sub v w)) := by
      rw [mul_sub, hCancelY]; real_grind
    calc
      mul (mul (mul (inverse (sqrt (NNReal.ofReal Z)).val) (inverse (sqrt (NNReal.ofReal Z)).val)) (mul γ γ))
          (mul (mul (sub (div sx γ) (mul (mul (selection.ofRat 2) a) (sub u w)))
                 (exp (neg (mul a (mul (sub u w) (sub u w))))))
               (mul (sub (div sy γ) (mul (mul (selection.ofRat 2) a) (sub v w)))
                 (exp (neg (mul a (mul (sub v w) (sub v w)))))))
          = mul (mul (inverse (sqrt (NNReal.ofReal Z)).val) (inverse (sqrt (NNReal.ofReal Z)).val))
              (mul (mul (mul γ (sub (div sx γ) (mul (mul (selection.ofRat 2) a) (sub u w))))
                     (exp (neg (mul a (mul (sub u w) (sub u w))))))
                   (mul (mul γ (sub (div sy γ) (mul (mul (selection.ofRat 2) a) (sub v w))))
                     (exp (neg (mul a (mul (sub v w) (sub v w))))))) := by real_grind
      _ = _ := by rw [f1, f2]; real_grind

/-- Finite-sample V-statistic non-negativity for the RBF sliced Stein kernel at
any precision `a ≥ 0` and any slice directions `(r, g)`. -/
@[trust_claim] theorem slicedRbfPrec_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) {a : Carrier} (ha : le zero a)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (slicedSteinKernel score r g (rbfKernelPrec 1 a)) xs) := by
  by_cases ha0 : a = zero
  · subst ha0
    have eqDot : ∀ x y : Fin d → Carrier,
        slicedSteinKernel score r g (rbfKernelPrec 1 zero) x y =
          FiniteVector.dotVector (vec1 (FiniteVector.dotVector (score x) r))
            (vec1 (FiniteVector.dotVector (score y) r)) := by
      intro x y
      have hHalf0 : half zero = zero := by
        have h := add_half zero; real_grind
      unfold slicedSteinKernel rbfKernelPrec vec1
      dsimp only
      show add (add (mul (mul (FiniteVector.dotVector (score x) r) (FiniteVector.dotVector (score y) r))
              (exp (neg (mul (half zero) _))))
            (mul (mul (FiniteVector.dotVector r g) (FiniteVector.dotVector (score x) r))
              (mul (mul zero _) _)))
          (add (mul (mul (FiniteVector.dotVector r g) (mul (neg (mul zero _)) _)) (FiniteVector.dotVector (score y) r))
            (mul (mul (FiniteVector.dotVector r g) (FiniteVector.dotVector r g))
              (mul (sub zero (mul (mul zero zero) _)) _))) =
        add zero (mul (FiniteVector.dotVector (score x) r) (FiniteVector.dotVector (score y) r))
      rw [hHalf0, zero_mul, neg_zero, exp_zero]
      real_grind
    have hV : vStatSum n (slicedSteinKernel score r g (rbfKernelPrec 1 zero)) xs =
        vStatSum n (fun x y => FiniteVector.dotVector (vec1 (FiniteVector.dotVector (score x) r))
          (vec1 (FiniteVector.dotVector (score y) r))) xs := by
      unfold vStatSum
      congr 1; apply List.map_congr_left; intro i _
      congr 1; apply List.map_congr_left; intro j _
      exact eqDot (xs i) (xs j)
    unfold vStatistic
    rw [hV, vStatSum_dotVector_eq_sqNorm]
    exact div_nonnegative (sqNorm_nonneg _) (by
      rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg)
  · have haPos : lt zero a := ⟨ha, fun rev => ha0 (le_antisymm rev ha)⟩
    exact vStatistic_nonneg_of_integral_features (ρ := volume)
      (g := fun w x => vec1 (slicedRbfFeature score r g a w x))
      (fun x y => slicedRbf_integral_rep score r g haPos x y) n xs

/-- Finite-sample V-statistic non-negativity for the RBF sliced Stein kernel
with bandwidth `σ > 0`. -/
@[trust_claim] theorem slicedRbf_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) {σ : Carrier} (hσ : lt zero σ)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (slicedSteinKernel score r g (rbfKernel 1 σ)) xs) :=
  slicedRbfPrec_vStatistic_nonneg score r g
    (le_of_lt (inverse_of_positive_positive (mul_positive hσ hσ))) n xs

/-- Population Sliced KSD² non-negativity for the RBF sliced Stein kernel at
any precision `a > 0`. -/
@[trust_claim] theorem slicedRbf_ksd_nonneg {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (qSF : Measure.SFinite q)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {a : Carrier} (ha : lt zero a)
    {μ : Carrier → Carrier} {ksdVal : Carrier}
    (featMean : ∀ w, HasRealIntegral q (fun x => slicedRbfFeature score r g a w x) (μ w))
    (jointMeas : MeasurableMap
      (Space.product (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)) borel)
      borel
      (fun p => FiniteVector.dotVector (vec1 (slicedRbfFeature score r g a p.2 p.1.1))
        (vec1 (slicedRbfFeature score r g a p.2 p.1.2))))
    (jointFinite : ENNReal.Finite (lintegral (Measure.prod (Measure.prod q q qSF) volume volumeSFinite)
      (fun p => ENNReal.ofReal (abs (FiniteVector.dotVector
        (vec1 (slicedRbfFeature score r g a p.2 p.1.1))
        (vec1 (slicedRbfFeature score r g a p.2 p.1.2)))))))
    (meanSqMeas : MeasurableMap borel borel (fun w => sqNorm (vec1 (μ w))))
    (ksdInt : HasRealIntegral (Measure.prod q q qSF)
      (fun xy => slicedSteinKernel score r g (rbfKernelPrec 1 a) xy.1 xy.2) ksdVal) :
    le zero ksdVal :=
  ksd_nonneg_of_integral_features qSF volumeSFinite
    (g := fun w x => vec1 (slicedRbfFeature score r g a w x))
    (μ := fun w => vec1 (μ w))
    (slicedRbf_integral_rep score r g ha)
    (fun w _ => featMean w)
    jointMeas jointFinite meanSqMeas ksdInt

/-- Exact Gaussian scale-mixture representation of the 1D IMQ sliced Stein kernel:
`h_{p, r, g}^{IMQ(c)}(x, y) = (1 / √π) ∫_ℝ exp(-c² t²) h_{p, r, g}^{RBF(2 t²)}(x, y) dt`. -/
@[trust_claim] theorem slicedImq_mixture_rep {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) {c : Carrier} (hc : lt zero c)
    (x y : Fin d → Carrier) :
    HasRealIntegral volume
      (fun t => mul (inverse (sqrt (NNReal.ofReal pi)).val)
        (mul (exp (neg (mul (mul c c) (mul t t))))
          (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) x y)))
      (slicedSteinKernel score r g (imqKernel 1 c hc) x y) := by
  let u := FiniteVector.dotVector g x
  let v := FiniteVector.dotVector g y
  let sx := FiniteVector.dotVector (score x) r
  let sy := FiniteVector.dotVector (score y) r
  let γ := FiniteVector.dotVector r g
  let A := add (mul c c) (mul (sub u v) (sub u v))
  have hA : lt zero A := by
    have hc2 := mul_positive hc hc
    have hd2 := mul_self_nonnegative (sub u v)
    show lt zero (add (mul c c) (mul (sub u v) (sub u v)))
    real_grind
  let rA := (sqrt (NNReal.ofReal A)).val
  have rPos : lt zero rA := sqrt_positive _ (by
    change lt zero (NNReal.toReal (NNReal.ofReal A))
    rw [NNReal.toReal_ofReal hA.1]; exact hA)
  have sqrtPiPos : lt zero (sqrt (NNReal.ofReal pi)).val := sqrt_positive _ (by
    change lt zero (NNReal.toReal (NNReal.ofReal pi))
    rw [NNReal.toReal_ofReal pi_positive.1]; exact pi_positive)
  have sqrtRatio : mul (inverse (sqrt (NNReal.ofReal pi)).val)
      (sqrt (NNReal.ofReal (div pi A))).val = inverse rA := by
    have p1 : mul (sqrt (NNReal.ofReal (div pi A))).val rA = (sqrt (NNReal.ofReal pi)).val := by
      have hSq : mul (mul (sqrt (NNReal.ofReal (div pi A))).val rA)
          (mul (sqrt (NNReal.ofReal (div pi A))).val rA) =
          mul (sqrt (NNReal.ofReal pi)).val (sqrt (NNReal.ofReal pi)).val := by
        have s1 : mul (sqrt (NNReal.ofReal (div pi A))).val (sqrt (NNReal.ofReal (div pi A))).val = div pi A := by
          have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal (div pi A)))
          rw [NNReal.toReal_mul, NNReal.toReal_ofReal (div_positive pi_positive hA).1] at h
          exact h
        have s2 : mul rA rA = A := by
          have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal A))
          rw [NNReal.toReal_mul, NNReal.toReal_ofReal hA.1] at h
          exact h
        have s3 : mul (sqrt (NNReal.ofReal pi)).val (sqrt (NNReal.ofReal pi)).val = pi := by
          have h := congrArg NNReal.toReal (sqrt_square (NNReal.ofReal pi))
          rw [NNReal.toReal_mul, NNReal.toReal_ofReal pi_positive.1] at h
          exact h
        calc
          mul (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (mul (sqrt (NNReal.ofReal (div pi A))).val rA)
              = mul (mul (sqrt (NNReal.ofReal (div pi A))).val (sqrt (NNReal.ofReal (div pi A))).val) (mul rA rA) := by real_grind
          _ = mul (div pi A) A := by rw [s1, s2]
          _ = pi := div_mul_cancel pi (nonzero_of_positive hA)
          _ = mul (sqrt (NNReal.ofReal pi)).val (sqrt (NNReal.ofReal pi)).val := s3.symm
      have nonnegL : le zero (mul (sqrt (NNReal.ofReal (div pi A))).val rA) :=
        mul_nonnegative (sqrt (NNReal.ofReal (div pi A))).property (le_of_lt rPos)
      have nonnegR : le zero (sqrt (NNReal.ofReal pi)).val := le_of_lt sqrtPiPos
      have diffZero : mul (sub (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val)
          (add (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val) = zero := by
        have expand : mul (sub (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val)
            (add (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val) =
            sub (mul (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (mul (sqrt (NNReal.ofReal (div pi A))).val rA))
              (mul (sqrt (NNReal.ofReal pi)).val (sqrt (NNReal.ofReal pi)).val) := by real_grind
        rw [expand, hSq, sub_self]
      have sumPos : lt zero (add (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val) := by
        real_grind
      have subZ : sub (mul (sqrt (NNReal.ofReal (div pi A))).val rA) (sqrt (NNReal.ofReal pi)).val = zero := by
        have h := mul_right_cancel_of_nonzero (nonzero_of_positive sumPos) (diffZero.trans (zero_mul _).symm)
        exact h
      real_grind
    apply mul_right_cancel_of_nonzero (nonzero_of_positive rPos)
    rw [inverse_mul_cancel (nonzero_of_positive rPos), mul_assoc, p1,
      inverse_mul_cancel (nonzero_of_positive sqrtPiPos)]
  have m0 := (gaussian_zeroth_moment hA).smul (inverse (sqrt (NNReal.ofReal pi)).val)
  rw [sqrtRatio] at m0
  have m2 := (gaussian_second_moment hA).smul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
  have m2Val : mul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
      (mul (inverse (mul (selection.ofRat 2) A)) (sqrt (NNReal.ofReal (div pi A))).val) =
      inverse (mul rA A) := by
    have twoNe : selection.ofRat 2 ≠ zero := nonzero_of_positive ofRat_two_positive
    have ANe : A ≠ zero := nonzero_of_positive hA
    have rNe : rA ≠ zero := nonzero_of_positive rPos
    rw [inverse_mul twoNe ANe, inverse_mul rNe ANe]
    calc
      mul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
          (mul (mul (inverse (selection.ofRat 2)) (inverse A)) (sqrt (NNReal.ofReal (div pi A))).val)
          = mul (mul (selection.ofRat 2) (inverse (selection.ofRat 2)))
              (mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (sqrt (NNReal.ofReal (div pi A))).val)
                (inverse A)) := by real_grind
      _ = mul (inverse rA) (inverse A) := by rw [mul_inverse_cancel twoNe, sqrtRatio, one_mul]
  rw [m2Val] at m2
  have m4 := (gaussian_fourth_moment hA).smul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
  have m4Val : mul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
      (mul (div (selection.ofRat 3) (mul (selection.ofRat 4) (mul A A))) (sqrt (NNReal.ofReal (div pi A))).val) =
      div (selection.ofRat 3) (mul rA (mul A A)) := by
    have fourPos : lt zero (selection.ofRat 4) := by
      rw [← ofRat_zero]; exact (ofRat_lt_iff 0 4).mpr (by decide +kernel)
    have fourNe : selection.ofRat 4 ≠ zero := nonzero_of_positive fourPos
    have A2Ne : mul A A ≠ zero := nonzero_of_positive (mul_positive hA hA)
    have rNe : rA ≠ zero := nonzero_of_positive rPos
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
      _ = mul (selection.ofRat 3) (mul (inverse rA) (inverse (mul A A))) := by
            rw [mul_inverse_cancel fourNe, sqrtRatio, one_mul]
  rw [m4Val] at m4
  let C0 := mul sx sy
  let C1 := add (mul (mul γ sx) (sub u v)) (add (neg (mul (mul γ (sub u v)) sy)) (mul γ γ))
  let C2 := neg (mul (mul γ γ) (mul (sub u v) (sub u v)))
  have combined := ((m0.smul C0).add (m2.smul C1)).add (m4.smul C2)
  have sqVec1 : sqNorm (subVector (vec1 u) (vec1 v)) = mul (sub u v) (sub u v) := by
    unfold sqNorm subVector vec1
    show add zero (mul (sub u v) (sub u v)) = mul (sub u v) (sub u v)
    rw [zero_add]
  have valEq : add (add (mul C0 (inverse rA)) (mul C1 (inverse (mul rA A))))
      (mul C2 (div (selection.ofRat 3) (mul rA (mul A A)))) =
      slicedSteinKernel score r g (imqKernel 1 c hc) x y := by
    unfold slicedSteinKernel imqKernel C0 C1 C2
    dsimp only
    change _ = add (add (mul (mul sx sy) (inverse (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))).val))
        (mul (mul γ sx) (div (sub u v) (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))).val
          (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v))))))))
      (add (mul (mul γ (neg (div (sub u v) (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))).val
          (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))))) sy)
        (mul (mul γ γ) (sub (inverse (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))).val
            (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v))))))
          (div (mul (selection.ofRat 3) (mul (sub u v) (sub u v)))
            (mul (sqrt (NNReal.ofReal (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v)))))).val
              (mul (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v))))
                (add (mul c c) (sqNorm (subVector (vec1 u) (vec1 v))))))))))
    rw [sqVec1]
    show _ = add (add (mul (mul sx sy) (inverse rA))
        (mul (mul γ sx) (div (sub u v) (mul rA A))))
      (add (mul (mul γ (neg (div (sub u v) (mul rA A)))) sy)
        (mul (mul γ γ) (sub (inverse (mul rA A))
          (div (mul (selection.ofRat 3) (mul (sub u v) (sub u v))) (mul rA (mul A A))))))
    rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
    real_grind
  rw [valEq] at combined
  refine combined.congr fun t => ?_
  have half2 : half (mul (selection.ofRat 2) (mul t t)) = mul t t := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hh := add_half (mul (selection.ofRat 2) (mul t t))
    rw [h2] at hh ⊢; real_grind
  have h4 : selection.ofRat 4 = mul (selection.ofRat 2) (selection.ofRat 2) := by
    rw [← ofRat_mul]; exact congrArg selection.ofRat (by decide +kernel)
  have expComb : mul (exp (neg (mul (mul c c) (mul t t))))
      (exp (neg (mul (mul t t) (mul (sub u v) (sub u v))))) =
      exp (neg (mul A (mul t t))) := by
    rw [← exp_add]; congr 1; unfold A; real_grind
  unfold slicedSteinKernel rbfKernelPrec C0 C1 C2
  dsimp only
  show add (add (mul (mul sx sy) (mul (inverse (sqrt (NNReal.ofReal pi)).val) (exp (neg (mul A (mul t t))))))
      (mul (add (mul (mul γ sx) (sub u v)) (add (neg (mul (mul γ (sub u v)) sy)) (mul γ γ)))
        (mul (mul (selection.ofRat 2) (inverse (sqrt (NNReal.ofReal pi)).val))
          (mul (mul t t) (exp (neg (mul A (mul t t))))))))
      (mul (neg (mul (mul γ γ) (mul (sub u v) (sub u v))))
        (mul (mul (selection.ofRat 4) (inverse (sqrt (NNReal.ofReal pi)).val))
          (mul (mul (mul t t) (mul t t)) (exp (neg (mul A (mul t t))))))) =
    mul (inverse (sqrt (NNReal.ofReal pi)).val)
      (mul (exp (neg (mul (mul c c) (mul t t))))
        (add (add (mul (mul sx sy) (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t)))
                (sqNorm (subVector (vec1 u) (vec1 v)))))))
              (mul (mul γ sx) (mul (mul (mul (selection.ofRat 2) (mul t t)) (sub u v))
                (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t)))
                  (sqNorm (subVector (vec1 u) (vec1 v)))))))))
          (add (mul (mul γ (mul (neg (mul (mul (selection.ofRat 2) (mul t t)) (sub u v)))
                (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t)))
                  (sqNorm (subVector (vec1 u) (vec1 v)))))))) sy)
            (mul (mul γ γ) (mul (sub (mul (selection.ofRat 2) (mul t t))
                (mul (mul (mul (selection.ofRat 2) (mul t t)) (mul (selection.ofRat 2) (mul t t)))
                  (mul (sub u v) (sub u v))))
                (exp (neg (mul (half (mul (selection.ofRat 2) (mul t t)))
                  (sqNorm (subVector (vec1 u) (vec1 v)))))))))))
  rw [sqVec1, half2, h4, ← expComb]
  real_grind

/-- Finite-sample V-statistic non-negativity for the 1D IMQ sliced Stein kernel
along any slice directions `(r, g)`. -/
@[trust_claim] theorem slicedImq_vStatistic_nonneg {d : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (r g : Fin d → Carrier) {c : Carrier} (hc : lt zero c)
    (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (slicedSteinKernel score r g (imqKernel 1 c hc)) xs) := by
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
          (vStatSum n (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t)))) xs)))
      (vStatSum n (slicedSteinKernel score r g (imqKernel 1 c hc)) xs) := by
    have raw : HasRealIntegral volume
        (fun t => additiveLaws.listSum ((List.finRange n).map fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            mul (inverse (sqrt (NNReal.ofReal pi)).val)
              (mul (exp (neg (mul (mul c c) (mul t t))))
                (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))))))
        (vStatSum n (slicedSteinKernel score r g (imqKernel 1 c hc)) xs) := by
      unfold vStatSum
      refine listSumInt (List.finRange n) _ _ fun i _ => ?_
      exact listSumInt (List.finRange n) _ _ fun j _ => slicedImq_mixture_rep score r g hc (xs i) (xs j)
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
              (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j)))) =
        mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (exp (neg (mul (mul c c) (mul t t)))))
          (additiveLaws.listSum ((List.finRange n).map fun j =>
            slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))) := by
      intro i
      rw [← pullOut]
      congr 1; apply List.map_congr_left; intro j _; exact (mul_assoc _ _ _).symm
    have eq2 : (List.finRange n).map (fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            mul (inverse (sqrt (NNReal.ofReal pi)).val)
              (mul (exp (neg (mul (mul c c) (mul t t))))
                (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j))))) =
        (List.finRange n).map (fun i =>
          mul (mul (inverse (sqrt (NNReal.ofReal pi)).val) (exp (neg (mul (mul c c) (mul t t)))))
            (additiveLaws.listSum ((List.finRange n).map fun j =>
              slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t))) (xs i) (xs j)))) :=
      List.map_congr_left fun i _ => eq1 i
    rw [eq2, pullOut, mul_assoc]
  have nonnegSum : le zero (vStatSum n (slicedSteinKernel score r g (imqKernel 1 c hc)) xs) := by
    refine vInt.value_nonnegative fun t => ?_
    have sqrtPiPos : lt zero (sqrt (NNReal.ofReal pi)).val := sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal pi))
      rw [NNReal.toReal_ofReal pi_positive.1]; exact pi_positive)
    have aNonneg : le zero (mul (selection.ofRat 2) (mul t t)) :=
      mul_nonnegative (le_of_lt ofRat_two_positive) (mul_self_nonnegative t)
    have vNonneg := slicedRbfPrec_vStatistic_nonneg score r g aNonneg n xs
    have vSumNonneg : le zero (vStatSum n
        (slicedSteinKernel score r g (rbfKernelPrec 1 (mul (selection.ofRat 2) (mul t t)))) xs) := by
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

/-- Multi-slice (ensemble) Stein kernel averaging `m` slice direction pairs `(r_k, g_k)`. -/
@[expose] noncomputable def multiSliceSteinKernel {d m : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    (K1 : DiffKernel 1) (x y : Fin d → Carrier) : Carrier :=
  div (finSum fun k => slicedSteinKernel score (slices k).1 (slices k).2 K1 x y)
      (selection.ofRat (m : Rat))

/-- The multi-slice Stein kernel is symmetric. -/
@[trust_claim] theorem multiSliceSteinKernel_symm {d m : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    (K1 : DiffKernel 1) (x y : Fin d → Carrier) :
    multiSliceSteinKernel score slices K1 x y = multiSliceSteinKernel score slices K1 y x := by
  unfold multiSliceSteinKernel
  congr 1; congr 1; funext k
  exact slicedSteinKernel_symm score (slices k).1 (slices k).2 K1 x y

/-- Null calibration of the multi-slice Stein kernel: if every slice kernel has
zero expectation under `p ⊗ p`, so does their average. -/
@[trust_claim] theorem multiSliceSteinKernel_integral_zero {d m : Nat}
    {p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    {K1 : DiffKernel 1}
    (eachZero : ∀ k, HasRealIntegral (Measure.prod p p pFinite)
      (fun xy => slicedSteinKernel score (slices k).1 (slices k).2 K1 xy.1 xy.2) zero) :
    HasRealIntegral (Measure.prod p p pFinite)
      (fun xy => multiSliceSteinKernel score slices K1 xy.1 xy.2) zero := by
  have summed := hasRealIntegral_finSum eachZero
  rw [finSum_zero] at summed
  have scaled := summed.smul (inverse (selection.ofRat (m : Rat)))
  rw [mul_zero] at scaled
  exact scaled.congr fun xy => by
    unfold multiSliceSteinKernel
    rw [div_eq_mul_inverse, mul_comm]

/-- Finite-sample V-statistic non-negativity for the multi-slice RBF Stein kernel. -/
@[trust_claim] theorem multiSliceRbf_vStatistic_nonneg {d m : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    {σ : Carrier} (hσ : lt zero σ) (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (multiSliceSteinKernel score slices (rbfKernel 1 σ)) xs) := by
  have listSum_finSum : ∀ {β : Type} (l : List β) (F : β → Fin m → Carrier),
      additiveLaws.listSum (l.map fun a => finSum (F a)) =
        finSum (fun k => additiveLaws.listSum (l.map fun a => F a k)) := by
    intro β l F
    induction l with
    | nil => exact finSum_zero.symm
    | cons a t ih =>
        show add (finSum (F a)) (additiveLaws.listSum (t.map fun b => finSum (F b))) =
          finSum (fun k => add (F a k) (additiveLaws.listSum (t.map fun b => F b k)))
        rw [ih, finSum_add]
  have listSum_div : ∀ {β : Type} (l : List β) (c : Carrier) (f : β → Carrier),
      additiveLaws.listSum (l.map fun a => div (f a) c) =
        div (additiveLaws.listSum (l.map f)) c := by
    intro β l c f
    induction l with
    | nil => show zero = div zero c; rw [div_eq_mul_inverse, zero_mul]
    | cons a t ih =>
        show add (div (f a) c) (additiveLaws.listSum (t.map fun b => div (f b) c)) =
          div (add (f a) (additiveLaws.listSum (t.map f))) c
        rw [ih, div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse, add_mul]
  have vSumEq : vStatSum n (multiSliceSteinKernel score slices (rbfKernel 1 σ)) xs =
      div (finSum fun k => vStatSum n (slicedSteinKernel score (slices k).1 (slices k).2 (rbfKernel 1 σ)) xs)
          (selection.ofRat (m : Rat)) := by
    unfold vStatSum multiSliceSteinKernel
    have innerEq : ∀ i : Fin n,
        additiveLaws.listSum ((List.finRange n).map fun j =>
          div (finSum fun k => slicedSteinKernel score (slices k).1 (slices k).2 (rbfKernel 1 σ) (xs i) (xs j))
            (selection.ofRat (m : Rat))) =
        div (finSum fun k => additiveLaws.listSum ((List.finRange n).map fun j =>
          slicedSteinKernel score (slices k).1 (slices k).2 (rbfKernel 1 σ) (xs i) (xs j)))
          (selection.ofRat (m : Rat)) := by
      intro i
      rw [listSum_div, listSum_finSum]
    have outerMap : (List.finRange n).map (fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            div (finSum fun k => slicedSteinKernel score (slices k).1 (slices k).2 (rbfKernel 1 σ) (xs i) (xs j))
              (selection.ofRat (m : Rat)))) =
        (List.finRange n).map (fun i =>
          div (finSum fun k => additiveLaws.listSum ((List.finRange n).map fun j =>
            slicedSteinKernel score (slices k).1 (slices k).2 (rbfKernel 1 σ) (xs i) (xs j)))
            (selection.ofRat (m : Rat))) :=
      List.map_congr_left fun i _ => innerEq i
    rw [outerMap, listSum_div, listSum_finSum]
  unfold vStatistic
  rw [vSumEq]
  have mNonneg : le zero (selection.ofRat (m : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 (m : Rat)).mpr Rat.natCast_nonneg
  have nNonneg : le zero (selection.ofRat ((n * n : Nat) : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg
  refine div_nonnegative (div_nonnegative (finSum_nonneg fun k => ?_) mNonneg) nNonneg
  cases n with
  | zero => exact le_refl zero
  | succ j =>
      have hnn : 0 < (j + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)
      have denPos : lt zero (selection.ofRat (((j + 1) * (j + 1) : Nat) : Rat)) := by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 (((j + 1) * (j + 1) : Nat) : Rat)).mpr (by exact_mod_cast hnn)
      have sc := mul_le_mul_nonnegative_left
        (slicedRbf_vStatistic_nonneg score (slices k).1 (slices k).2 hσ (j + 1) xs) (le_of_lt denPos)
      unfold vStatistic at sc
      rw [mul_zero, mul_div_cancel _ (nonzero_of_positive denPos)] at sc
      exact sc

/-- Finite-sample V-statistic non-negativity for the multi-slice IMQ Stein kernel. -/
@[trust_claim] theorem multiSliceImq_vStatistic_nonneg {d m : Nat}
    (score : (Fin d → Carrier) → (Fin d → Carrier))
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    {c : Carrier} (hc : lt zero c) (n : Nat) (xs : Fin n → Fin d → Carrier) :
    le zero (vStatistic n (multiSliceSteinKernel score slices (imqKernel 1 c hc)) xs) := by
  have listSum_finSum : ∀ {β : Type} (l : List β) (F : β → Fin m → Carrier),
      additiveLaws.listSum (l.map fun a => finSum (F a)) =
        finSum (fun k => additiveLaws.listSum (l.map fun a => F a k)) := by
    intro β l F
    induction l with
    | nil => exact finSum_zero.symm
    | cons a t ih =>
        show add (finSum (F a)) (additiveLaws.listSum (t.map fun b => finSum (F b))) =
          finSum (fun k => add (F a k) (additiveLaws.listSum (t.map fun b => F b k)))
        rw [ih, finSum_add]
  have listSum_div : ∀ {β : Type} (l : List β) (c' : Carrier) (f : β → Carrier),
      additiveLaws.listSum (l.map fun a => div (f a) c') =
        div (additiveLaws.listSum (l.map f)) c' := by
    intro β l c' f
    induction l with
    | nil => show zero = div zero c'; rw [div_eq_mul_inverse, zero_mul]
    | cons a t ih =>
        show add (div (f a) c') (additiveLaws.listSum (t.map fun b => div (f b) c')) =
          div (add (f a) (additiveLaws.listSum (t.map f))) c'
        rw [ih, div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse, add_mul]
  have vSumEq : vStatSum n (multiSliceSteinKernel score slices (imqKernel 1 c hc)) xs =
      div (finSum fun k => vStatSum n (slicedSteinKernel score (slices k).1 (slices k).2 (imqKernel 1 c hc)) xs)
          (selection.ofRat (m : Rat)) := by
    unfold vStatSum multiSliceSteinKernel
    have innerEq : ∀ i : Fin n,
        additiveLaws.listSum ((List.finRange n).map fun j =>
          div (finSum fun k => slicedSteinKernel score (slices k).1 (slices k).2 (imqKernel 1 c hc) (xs i) (xs j))
            (selection.ofRat (m : Rat))) =
        div (finSum fun k => additiveLaws.listSum ((List.finRange n).map fun j =>
          slicedSteinKernel score (slices k).1 (slices k).2 (imqKernel 1 c hc) (xs i) (xs j)))
          (selection.ofRat (m : Rat)) := by
      intro i
      rw [listSum_div, listSum_finSum]
    have outerMap : (List.finRange n).map (fun i =>
          additiveLaws.listSum ((List.finRange n).map fun j =>
            div (finSum fun k => slicedSteinKernel score (slices k).1 (slices k).2 (imqKernel 1 c hc) (xs i) (xs j))
              (selection.ofRat (m : Rat)))) =
        (List.finRange n).map (fun i =>
          div (finSum fun k => additiveLaws.listSum ((List.finRange n).map fun j =>
            slicedSteinKernel score (slices k).1 (slices k).2 (imqKernel 1 c hc) (xs i) (xs j)))
            (selection.ofRat (m : Rat))) :=
      List.map_congr_left fun i _ => innerEq i
    rw [outerMap, listSum_div, listSum_finSum]
  unfold vStatistic
  rw [vSumEq]
  have mNonneg : le zero (selection.ofRat (m : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 (m : Rat)).mpr Rat.natCast_nonneg
  have nNonneg : le zero (selection.ofRat ((n * n : Nat) : Rat)) := by
    rw [← ofRat_zero]; exact (ofRat_le_iff 0 ((n * n : Nat) : Rat)).mpr Rat.natCast_nonneg
  refine div_nonnegative (div_nonnegative (finSum_nonneg fun k => ?_) mNonneg) nNonneg
  cases n with
  | zero => exact le_refl zero
  | succ j =>
      have hnn : 0 < (j + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)
      have denPos : lt zero (selection.ofRat (((j + 1) * (j + 1) : Nat) : Rat)) := by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 (((j + 1) * (j + 1) : Nat) : Rat)).mpr (by exact_mod_cast hnn)
      have sc := mul_le_mul_nonnegative_left
        (slicedImq_vStatistic_nonneg score (slices k).1 (slices k).2 hc (j + 1) xs) (le_of_lt denPos)
      unfold vStatistic at sc
      rw [mul_zero, mul_div_cancel _ (nonzero_of_positive denPos)] at sc
      exact sc

/-- Exact unbiasedness of the single-slice KSD² U-statistic on `n ≥ 2` i.i.d. draws. -/
@[trust_claim] theorem slicedStein_uStatistic_unbiased {d : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (hProb : Measure.IsProbability q)
    {n : Nat} (hn : 2 ≤ n)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (r g : Fin d → Carrier) {K1 : DiffKernel 1} {sksd : Carrier}
    (pairInt : HasRealIntegral (Measure.prod q q (Measure.SFinite.ofFinite hProb.to_finite))
      (fun xy => slicedSteinKernel score r g K1 xy.1 xy.2) sksd) :
    HasRealIntegral (power q (Measure.SFinite.ofFinite hProb.to_finite) n)
      (uStatistic n (slicedSteinKernel score r g K1)) sksd :=
  uStatistic_unbiased hProb hn pairInt

/-- Exact unbiasedness of the multi-slice KSD² U-statistic on `n ≥ 2` i.i.d. draws. -/
@[trust_claim] theorem multiSliceStein_uStatistic_unbiased {d m : Nat}
    {q : Measure (Space.pi fun _ : Fin d => borel)} (hProb : Measure.IsProbability q)
    {n : Nat} (hn : 2 ≤ n)
    {score : (Fin d → Carrier) → (Fin d → Carrier)}
    (slices : Fin m → (Fin d → Carrier) × (Fin d → Carrier))
    {K1 : DiffKernel 1} {sksd : Carrier}
    (pairInt : HasRealIntegral (Measure.prod q q (Measure.SFinite.ofFinite hProb.to_finite))
      (fun xy => multiSliceSteinKernel score slices K1 xy.1 xy.2) sksd) :
    HasRealIntegral (power q (Measure.SFinite.ofFinite hProb.to_finite) n)
      (uStatistic n (multiSliceSteinKernel score slices K1)) sksd :=
  uStatistic_unbiased hProb hn pairInt

/-- Random-slice population Sliced KSD² null calibration: integrating a slice
distribution `ν` over `(r, g)` against `q ⊗ p` yields `0` whenever `ν`-almost
every slice has zero KSD². -/
@[trust_claim] theorem randomSliceStein_integral_zero {d : Nat}
    {ν : Measure (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel))}
    {p : Measure (Space.pi fun _ : Fin d => borel)}
    (pFinite : Measure.SFinite p)
    {score : (Fin d → Carrier) → (Fin d → Carrier)} {K1 : DiffKernel 1}
    (jointMeas : MeasurableMap
      (Space.product
        (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel))
        (Space.product (Space.pi fun _ : Fin d => borel) (Space.pi fun _ : Fin d => borel)))
      borel
      (fun pair => slicedSteinKernel score pair.1.1 pair.1.2 K1 pair.2.1 pair.2.2))
    (jointFinite : ENNReal.Finite (lintegral
      (Measure.prod ν (Measure.prod p p pFinite) (Measure.SFinite.prod pFinite pFinite))
      (fun pair => ENNReal.ofReal (abs (slicedSteinKernel score pair.1.1 pair.1.2 K1 pair.2.1 pair.2.2)))))
    (sliceZero : ν.AE fun rg =>
      HasRealIntegral (Measure.prod p p pFinite)
        (fun xy => slicedSteinKernel score rg.1 rg.2 K1 xy.1 xy.2) zero) :
    HasRealIntegral
      (Measure.prod ν (Measure.prod p p pFinite) (Measure.SFinite.prod pFinite pFinite))
      (fun pair => slicedSteinKernel score pair.1.1 pair.1.2 K1 pair.2.1 pair.2.2) zero :=
  hasRealIntegral_prod_zero ν (Measure.prod p p pFinite) (Measure.SFinite.prod pFinite pFinite)
    jointMeas jointFinite sliceZero

end

end Probability.Inference.Stein
