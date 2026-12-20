module

public import Probability.Inference.Necessity.Reciprocal
public import Probability.Inference.Ravi
public import Probability.Measure.Divergence
public import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Necessity.Divergence

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Analysis.Logarithm
open Probability.Inference
open Probability.Inference.Necessity.Weighting (bools point fair halfMass lintegral_fair
  fair_probability rationalWeight ofRat_congr)
open Probability.Inference.Necessity.Reciprocal (twoPoints halfWeight mixingDensity
  componentDensity metaDensity metaKernel joint raviLaw raviTarget ravi_support_necessary)

public section

private theorem hasRealIntegral_twoPoint {μ : Measure bools}
    {wt wf : NNReal}
    (atTrue : μ (Set.singleton true) = ENNReal.finite wt)
    (atFalse : μ (Set.singleton false) = ENNReal.finite wf)
    (f : Bool → Carrier) :
    HasRealIntegral μ f (add (mul wt.toReal (f true)) (mul wf.toReal (f false))) := by
  have hDecomp : μ = Measure.add (Measure.smul (ENNReal.finite wt) (Measure.dirac bools true))
      (Measure.smul (ENNReal.finite wf) (Measure.dirac bools false)) := by
    apply Measure.ext
    intro E _
    have splitE : E = Set.union (Set.inter E (Set.singleton true)) (Set.inter E (Set.singleton false)) := by
      apply Set.ext
      intro b
      cases b <;> simp [Set.union, Set.inter, Set.singleton]
    have disj : Set.Disjoint (Set.inter E (Set.singleton true)) (Set.inter E (Set.singleton false)) := by
      intro b ⟨_, h1⟩ ⟨_, h2⟩
      cases b <;> simp [Set.singleton] at h1 h2
    rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _)]
    conv => lhs; rw [splitE]
    rw [Measure.union_disjoint μ (Space.discrete_measurable _) (Space.discrete_measurable _) disj]
    congr 1
    · by_cases ht : E true
      · have eqT : Set.inter E (Set.singleton true) = Set.singleton true :=
          Set.ext fun b => by cases b <;> simp [Set.inter, Set.singleton, ht]
        rw [eqT, atTrue, Measure.dirac_apply_of_mem bools true (Space.discrete_measurable E) ht, ENNReal.mul_one]
      · have eqE : Set.inter E (Set.singleton true) = Set.empty :=
          Set.ext fun b => ⟨fun ⟨h1, h2⟩ => ht (h2 ▸ h1), False.elim⟩
        rw [eqE, Measure.empty_apply, Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable E) ht,
          ENNReal.mul_zero]
    · by_cases hf : E false
      · have eqF : Set.inter E (Set.singleton false) = Set.singleton false :=
          Set.ext fun b => by cases b <;> simp [Set.inter, Set.singleton, hf]
        rw [eqF, atFalse, Measure.dirac_apply_of_mem bools false (Space.discrete_measurable E) hf, ENNReal.mul_one]
      · have eqE : Set.inter E (Set.singleton false) = Set.empty :=
          Set.ext fun b => ⟨fun ⟨h1, h2⟩ => hf (h2 ▸ h1), False.elim⟩
        rw [eqE, Measure.empty_apply, Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable E) hf,
          ENNReal.mul_zero]
  have hDirac : ∀ b : Bool, HasRealIntegral (Measure.dirac bools b) f (f b) := by
    intro b
    have pConst := HasRealIntegral.const (Measure.IsProbability.dirac bools b) (f b)
    refine pConst.congr_ae (MeasurableMap.from_discrete borel f) ?_
    have nullDiff : (Measure.dirac bools b) (fun x => f b ≠ f x) = ENNReal.zero :=
      Measure.dirac_apply_of_not_mem _ _ (Space.discrete_measurable _) (fun h => h rfl)
    exact Measure.NullSet.mono nullDiff fun _ h => h
  rw [hDecomp]
  exact add_hasRealIntegral (smul_hasRealIntegral _ f wt (hDirac true))
    (smul_hasRealIntegral _ f wf (hDirac false))

/-- Target density `p(true) = 1/4, p(false) = 3/4` against counting measure `twoPoints`. -/
@[expose] noncomputable def quarterWeight : NNReal := rationalWeight (1 / 4) (by decide +kernel)

/-- Weight `3/4`. -/
@[expose] noncomputable def threeQuarterWeight : NNReal := rationalWeight (3 / 4) (by decide +kernel)

/-- Density `p(true) = 1/4, p(false) = 3/4`. -/
@[expose] noncomputable def missingSupportP (b : Bool) : ENNReal :=
  if b then ENNReal.finite quarterWeight else ENNReal.finite threeQuarterWeight

/-- Density `q(true) = 1, q(false) = 0` (Dirac at `true`). -/
@[expose] noncomputable def missingSupportQ (b : Bool) : ENNReal :=
  if b then ENNReal.one else ENNReal.zero

/-- Target measure `μ = (1/4) δ_true + (3/4) δ_false`. -/
@[expose] noncomputable def missingSupportMu : Measure bools :=
  Measure.add
    (Measure.smul (ENNReal.finite quarterWeight) (Measure.dirac bools true))
    (Measure.smul (ENNReal.finite threeQuarterWeight) (Measure.dirac bools false))

/-- Proposal measure `ν = δ_true`, missing the support point `false`. -/
@[expose] noncomputable def missingSupportNu : Measure bools :=
  Measure.dirac bools true

private theorem log_lt_zero_of_lt_one {x : Carrier} (xPos : lt zero x) (xLt1 : lt x one) :
    lt (logIntegral x) zero := by
  rw [← log_one]
  exact log_strict x one xPos xLt1

/-- Necessity Counterexample 3: mapping `log 0 ↦ 0` on missing support produces
finite, strictly negative expectations under BOTH `logIntegral (densityRatio p q)`
and `logIntegral p - logIntegral q`, whereas true `KL(μ ‖ ν) = +∞`. -/
@[trust_claim] theorem zero_clipped_log_unsound :
    kl missingSupportMu missingSupportNu = ENNReal.top ∧
    (∃ v₁ : Carrier,
      HasRealIntegral missingSupportMu
        (fun b => logIntegral (densityRatio missingSupportP missingSupportQ b).toReal) v₁ ∧
      lt v₁ zero) ∧
    (∃ v₂ : Carrier,
      HasRealIntegral missingSupportMu
        (fun b => sub (logIntegral (missingSupportP b).toReal) (logIntegral (missingSupportQ b).toReal)) v₂ ∧
      lt v₂ zero) := by
  have muAtTrue : missingSupportMu (Set.singleton true) = ENNReal.finite quarterWeight := by
    unfold missingSupportMu
    rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
      Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero]
  have muAtFalse : missingSupportMu (Set.singleton false) = ENNReal.finite threeQuarterWeight := by
    unfold missingSupportMu
    rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
      Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
      ENNReal.mul_zero, ENNReal.mul_one, ENNReal.zero_add]
  have notAC : ¬ Measure.AbsolutelyContinuous missingSupportMu missingSupportNu := by
    intro hAC
    have nuNull : missingSupportNu (Set.singleton false) = ENNReal.zero :=
      Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h)
    have muNull := hAC (Space.discrete_measurable (Set.singleton false)) nuNull
    rw [muAtFalse] at muNull
    have bound : ENNReal.le (ENNReal.ofRat (3 / 4) (by decide +kernel))
        (ENNReal.ofRat 0 (by decide +kernel)) := by
      rw [ENNReal.ofRat_zero]
      exact muNull ▸ ENNReal.le_refl _
    exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)
  have qPos : lt zero quarterWeight.toReal := by
    show lt zero (selection.ofRat (1 / 4))
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 (1 / 4)).mpr (by decide +kernel)
  have qLt1 : lt quarterWeight.toReal one := by
    show lt (selection.ofRat (1 / 4)) one
    rw [← ofRat_one]
    exact (ofRat_lt_iff (1 / 4) 1).mpr (by decide +kernel)
  have tqPos : lt zero threeQuarterWeight.toReal := by
    show lt zero (selection.ofRat (3 / 4))
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 (3 / 4)).mpr (by decide +kernel)
  have tqLt1 : lt threeQuarterWeight.toReal one := by
    show lt (selection.ofRat (3 / 4)) one
    rw [← ofRat_one]
    exact (ofRat_lt_iff (3 / 4) 1).mpr (by decide +kernel)
  have logQNeg : lt (logIntegral quarterWeight.toReal) zero := log_lt_zero_of_lt_one qPos qLt1
  have logTQNeg : lt (logIntegral threeQuarterWeight.toReal) zero := log_lt_zero_of_lt_one tqPos tqLt1
  refine ⟨kl_of_not_ac notAC, ?_, ?_⟩
  · refine ⟨_, hasRealIntegral_twoPoint muAtTrue muAtFalse _, ?_⟩
    have ratioTrue : densityRatio missingSupportP missingSupportQ true = quarterWeight := by
      classical
      unfold densityRatio missingSupportP missingSupportQ
      simp only [↓reduceIte]
      have oneNe0 : ENNReal.one ≠ ENNReal.zero := ENNReal.one_ne_zero
      show (if ENNReal.one = ENNReal.zero then NNReal.zero else NNReal.div quarterWeight NNReal.one) = quarterWeight
      rw [ite_eq_right oneNe0]
      apply NNReal.ext
      rw [NNReal.toReal_div, NNReal.toReal_one, div_one]
    have ratioFalse : densityRatio missingSupportP missingSupportQ false = NNReal.zero := by
      unfold densityRatio missingSupportP missingSupportQ
      simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ratioTrue, ratioFalse, NNReal.toReal_zero, log_of_nonpositive zero (le_refl zero),
      mul_zero, add_zero]
    have prodNeg : lt (mul quarterWeight.toReal (logIntegral quarterWeight.toReal))
        (mul quarterWeight.toReal zero) := mul_lt_mul_positive_left logQNeg qPos
    rwa [mul_zero] at prodNeg
  · refine ⟨_, hasRealIntegral_twoPoint muAtTrue muAtFalse _, ?_⟩
    show lt (add (mul quarterWeight.toReal (sub (logIntegral quarterWeight.toReal) (logIntegral one)))
        (mul threeQuarterWeight.toReal (sub (logIntegral threeQuarterWeight.toReal) (logIntegral zero)))) zero
    rw [log_one, log_of_nonpositive zero (le_refl zero), sub_zero, sub_zero]
    have t1 : lt (mul quarterWeight.toReal (logIntegral quarterWeight.toReal)) zero := by
      have h := mul_lt_mul_positive_left logQNeg qPos
      rwa [mul_zero] at h
    have t2 : lt (mul threeQuarterWeight.toReal (logIntegral threeQuarterWeight.toReal)) zero := by
      have h := mul_lt_mul_positive_left logTQNeg tqPos
      rwa [mul_zero] at h
    have sumNeg := lt_trans ((add_lt_add_right_iff (shift := mul threeQuarterWeight.toReal (logIntegral threeQuarterWeight.toReal))).mpr t1)
      (by rwa [zero_add])
    exact sumNeg

/-- The value marginal `Q(true) = 3/4, Q(false) = 1/4` of `Necessity.Reciprocal.joint`. -/
@[expose] noncomputable def raviMarginalQ : Measure bools :=
  Measure.add
    (Measure.smul (ENNReal.finite threeQuarterWeight) (Measure.dirac bools true))
    (Measure.smul (ENNReal.finite quarterWeight) (Measure.dirac bools false))

/-- Reverse RAVI density estimate `j(false, u) / r(u | false)` at `x = false`
for `Necessity.Reciprocal`'s mixture and fair meta-kernel: equals `0` at
`u = true` (where `Q ⋉ R ≪̸ J`) and `1/2` at `u = false`. -/
@[expose] noncomputable def raviReverseEstAtFalse (u : Bool) : NNReal :=
  raviEstimate
    (fun pair => NNReal.mul (mixingDensity pair.2) (componentDensity pair))
    metaDensity (false, u)

/-- Necessity Counterexample 4a (`Q ⋉ R ≪̸ J`): on `Necessity.Reciprocal`'s
mixture, the fair meta-kernel puts mass `1/2` on `u = true` at `x = false`
where `j(false, true) = 0`. Even though the reverse estimate `j/r` is unbiased
for `q(false) = 1/4`, evaluating `-logIntegral (j/r)` gives `(1/2) log 2`,
strictly below true `KL(δ_false ‖ Q) = log 4` (and forward RAVI fails
`ProperlyWeighted twoPoints raviLaw`). -/
@[trust_claim] theorem ravi_forward_support_violation_breaks_kl_bound :
    ¬ ProperlyWeighted twoPoints raviLaw ∧
    lintegral (metaKernel false) (fun u => ENNReal.finite (raviReverseEstAtFalse u)) =
      ENNReal.finite quarterWeight ∧
    kl (Measure.dirac bools false) raviMarginalQ = ENNReal.ofReal (logIntegral (selection.ofRat 4)) ∧
    ∃ estVal : Carrier,
      HasRealIntegral (metaKernel false)
        (fun u => neg (logIntegral (raviReverseEstAtFalse u).toReal)) estVal ∧
      lt estVal (logIntegral (selection.ofRat 4)) := by
  have estTrue : raviReverseEstAtFalse true = NNReal.zero := by
    unfold raviReverseEstAtFalse raviEstimate componentDensity
    dsimp only
    rw [NNReal.mul_zero, NNReal.zero_mul]
  have estFalse : raviReverseEstAtFalse false = halfWeight := by
    unfold raviReverseEstAtFalse raviEstimate mixingDensity componentDensity metaDensity
    apply NNReal.ext
    rw [NNReal.toReal_mul, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one]
    show mul (mul (selection.ofRat (1 / 2)) (selection.ofRat (1 / 2)))
        (div one (selection.ofRat (1 / 2))) = selection.ofRat (1 / 2)
    have hHalf : selection.ofRat (1 / 2) ≠ zero := by
      intro h0
      have lt0 : lt zero (selection.ofRat (1 / 2)) := by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 (1 / 2)).mpr (by decide +kernel)
      exact lt0.2 (h0 ▸ le_refl zero)
    rw [div_eq_mul_inverse, one_mul, mul_assoc, mul_inverse_cancel hHalf, mul_one]
  have unbiasedAtFalse : lintegral (metaKernel false) (fun u => ENNReal.finite (raviReverseEstAtFalse u)) =
      ENNReal.finite quarterWeight := by
    show lintegral (fair bools true false) _ = _
    rw [lintegral_fair bools true false (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
      estTrue, estFalse]
    show ENNReal.mul halfMass (ENNReal.add ENNReal.zero halfMass) = ENNReal.ofRat (1 / 4) (by decide +kernel)
    rw [ENNReal.zero_add, halfMass, ← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel)]
    exact ofRat_congr (by decide +kernel) _ _
  have qAtTrue : raviMarginalQ (Set.singleton true) = ENNReal.finite threeQuarterWeight := by
    unfold raviMarginalQ
    rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
      Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero]
  have qAtFalse : raviMarginalQ (Set.singleton false) = ENNReal.finite quarterWeight := by
    unfold raviMarginalQ
    rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
      Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
      ENNReal.mul_zero, ENNReal.mul_one, ENNReal.zero_add]
  have qProb : Measure.IsProbability raviMarginalQ := by
    constructor
    unfold raviMarginalQ
    rw [Measure.add_apply_measurable _ _ bools.univ,
      Measure.smul_apply_measurable _ _ bools.univ,
      Measure.smul_apply_measurable _ _ bools.univ,
      Measure.dirac_apply_univ, Measure.dirac_apply_univ, ENNReal.mul_one, ENNReal.mul_one]
    show ENNReal.add (ENNReal.ofRat (3 / 4) (by decide +kernel))
        (ENNReal.ofRat (1 / 4) (by decide +kernel)) = ENNReal.one
    rw [← ENNReal.ofRat_add _ _ (by decide +kernel) (by decide +kernel),
      ofRat_congr (show (3 / 4 : Rat) + 1 / 4 = 1 by decide +kernel) _ (by decide +kernel),
      ENNReal.ofRat_one]
  let dens : Bool → ENNReal := fun b => if b then ENNReal.zero else ENNReal.ofRat 4 (by decide +kernel)
  have isDens : Measure.IsDensity (Measure.dirac bools false) raviMarginalQ dens := by
    rw [Measure.IsDensity]
    apply Measure.ext
    intro E _
    rw [Measure.withDensity_apply raviMarginalQ dens (Space.discrete_measurable _),
      ← lintegral_indicator raviMarginalQ E (Space.discrete_measurable _)]
    have qEq : raviMarginalQ = Measure.add
        (Measure.smul (ENNReal.finite threeQuarterWeight) (Measure.dirac bools true))
        (Measure.smul (ENNReal.finite quarterWeight) (Measure.dirac bools false)) := rfl
    rw [qEq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    have atT : ennrealIndicator E dens true = ENNReal.zero := by
      by_cases ht : E true
      · rw [ennrealIndicator_of_mem ht]; rfl
      · rw [ennrealIndicator_of_not_mem ht]
    rw [atT, ENNReal.mul_zero, ENNReal.zero_add]
    by_cases hf : E false
    · rw [Measure.dirac_apply_of_mem _ _ (Space.discrete_measurable _) hf,
        ennrealIndicator_of_mem hf]
      show ENNReal.one = ENNReal.mul (ENNReal.ofRat (1 / 4) (by decide +kernel))
        (ENNReal.ofRat 4 (by decide +kernel))
      rw [← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel),
        ofRat_congr (show (1 / 4 : Rat) * 4 = 1 by decide +kernel) _ (by decide +kernel),
        ENNReal.ofRat_one]
    · rw [Measure.dirac_apply_of_not_mem _ _ (Space.discrete_measurable _) hf,
        ennrealIndicator_of_not_mem hf, ENNReal.mul_zero]
  have klVal : kl (Measure.dirac bools false) raviMarginalQ =
      ENNReal.ofReal (logIntegral (selection.ofRat 4)) := by
    have pConst := HasRealIntegral.const (Measure.IsProbability.dirac bools false)
      (logIntegral (selection.ofRat 4))
    have diracInt : HasRealIntegral (Measure.dirac bools false)
        (fun b => logRatioReal (dens b)) (logIntegral (selection.ofRat 4)) := by
      refine pConst.congr_ae (logRatioReal_comp_measurable
        (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))) ?_
      have nullDiff : (Measure.dirac bools false)
          (fun b => logIntegral (selection.ofRat 4) ≠ logRatioReal (dens b)) = ENNReal.zero := by
        apply Measure.dirac_apply_of_not_mem _ _ (Space.discrete_measurable _)
        intro h
        apply h
        show logIntegral (selection.ofRat 4) = logIntegral (ENNReal.ofRat 4 (by decide +kernel)).toReal
        rw [ENNReal.toReal_ofRat]
      exact Measure.NullSet.mono nullDiff fun _ h => h
    exact (kl_eq_ofReal_of_hasRealIntegral (Measure.IsProbability.dirac bools false) qProb
      (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))
      isDens diracInt).1
  have metaAtTrue : metaKernel false (Set.singleton true) = ENNReal.finite halfWeight := by
    show fair bools true false (Set.singleton true) = ENNReal.finite halfWeight
    rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
      Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
      ENNReal.add_zero, ENNReal.mul_one]
    rfl
  have metaAtFalse : metaKernel false (Set.singleton false) = ENNReal.finite halfWeight := by
    show fair bools true false (Set.singleton false) = ENNReal.finite halfWeight
    rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
      Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
      ENNReal.zero_add, ENNReal.mul_one]
    rfl
  refine ⟨ravi_support_necessary.2.2, unbiasedAtFalse, klVal, ?_⟩
  refine ⟨_, hasRealIntegral_twoPoint metaAtTrue metaAtFalse _, ?_⟩
  rw [estTrue, estFalse, NNReal.toReal_zero, log_of_nonpositive zero (le_refl zero), neg_zero,
    mul_zero, zero_add]
  have twoPos : lt zero (selection.ofRat 2) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 2).mpr (by decide +kernel)
  have oneLtTwo : lt one (selection.ofRat 2) := by
    rw [← ofRat_one]; exact (ofRat_lt_iff 1 2).mpr (by decide +kernel)
  have log2Pos : lt zero (logIntegral (selection.ofRat 2)) := by
    rw [← log_one]; exact log_strict one (selection.ofRat 2) one_positive oneLtTwo
  have halfEqInv2 : halfWeight.toReal = inverse (selection.ofRat 2) := by
    show selection.ofRat (1 / 2) = inverse (selection.ofRat 2)
    have twoNe : selection.ofRat 2 ≠ zero := (positive_iff_nonnegative_and_nonzero.mp twoPos).2
    apply mul_right_cancel_of_nonzero (factor := selection.ofRat 2) twoNe
    rw [inverse_mul_cancel twoNe, ← ofRat_mul,
      show (1 / 2 : Rat) * 2 = 1 by decide +kernel, ofRat_one]
  have negLogHalf : neg (logIntegral halfWeight.toReal) = logIntegral (selection.ofRat 2) := by
    rw [halfEqInv2, log_inverse (selection.ofRat 2) twoPos, neg_neg]
  have log4Eq : logIntegral (selection.ofRat 4) = add (logIntegral (selection.ofRat 2)) (logIntegral (selection.ofRat 2)) := by
    have fourEq : selection.ofRat 4 = mul (selection.ofRat 2) (selection.ofRat 2) := by
      rw [← ofRat_mul]
      exact congrArg selection.ofRat (by decide +kernel)
    rw [fourEq, log_mul (selection.ofRat 2) (selection.ofRat 2) twoPos twoPos]
  rw [negLogHalf, log4Eq]
  have halfLt1 : lt halfWeight.toReal one := by
    show lt (selection.ofRat (1 / 2)) one
    rw [← ofRat_one]; exact (ofRat_lt_iff (1 / 2) 1).mpr (by decide +kernel)
  have step1 : lt (mul halfWeight.toReal (logIntegral (selection.ofRat 2)))
      (mul one (logIntegral (selection.ofRat 2))) :=
    mul_lt_mul_positive_right halfLt1 log2Pos
  rw [one_mul] at step1
  have step2 : lt (logIntegral (selection.ofRat 2))
      (add (logIntegral (selection.ofRat 2)) (logIntegral (selection.ofRat 2))) := by
    have h := (add_lt_add_left_iff (shift := logIntegral (selection.ofRat 2))).mpr log2Pos
    rwa [add_zero] at h
  exact lt_trans step1 step2

theorem unitBool_measurable (S : Set (Unit × Bool)) :
    (Space.product point bools).Measurable S := by
  have eqPre : S = Set.preimage Prod.snd (fun b => S ((), b)) :=
    Set.ext fun ⟨(), b⟩ => Iff.rfl
  rw [eqPre]
  exact Space.second_measurable point bools (Space.discrete_measurable _)

/-- Counterexample showing why reverse support coverage (`J ≪ Q ⋉ R`) is
necessary for RAVI and AIDE divergence bounds: when a meta-proposal assigns
zero probability to an auxiliary value the forward sampler can visit, the
forward weight estimator drops below the true `KL(Q ‖ Q) = 0` and the reverse
density estimate underestimates `q(())` instead of remaining unbiased.

Constructed on a single-point target `Q = δ_()` with fair auxiliary
`u ~ Bernoulli(1/2)` (`j((), u) = 1/2`) and concentrated meta-proposal
`R(()) = δ_true` (`r((), true) = 1, r((), false) = 0`): `J ≪̸ Q ⋉ R`, the
forward RAVI weight `r/j` is a valid `StrictReciprocal` sampler (`E[r/j] = 1`)
whose `logIntegral`-clipped expectation `E_J[-logIntegral (r/j)] = -(1/2) log 2`
lies strictly below `KL(Q ‖ Q) = 0`, and the reverse estimate `j/r` has mean
`1/2 ≠ 1 = q(())`, violating `UnbiasedEstimate`. -/
@[trust_claim] theorem ravi_reverse_support_violation_breaks_kl_bound :
    let J := Measure.prod (Measure.dirac point ()) (fair bools true false)
      (Measure.SFinite.ofFinite (fair_probability bools true false).to_finite)
    let R : Kernel point bools := Kernel.const point (Measure.dirac bools true)
    let q := Measure.dirac point ()
    let jDens : Unit × Bool → NNReal := fun _ => halfWeight
    let rDens : Unit × Bool → NNReal := fun pair => if pair.2 then NNReal.one else NNReal.zero
    let fwdLaw := J.map (fun pair => (pair.1, raviWeight jDens rDens pair))
      (fun {_} _ => unitBool_measurable _)
    ¬ Measure.AbsolutelyContinuous J (q.semiproduct R (Kernel.IsSFinite.ofMarkov fun _ => Measure.IsProbability.dirac bools true)) ∧
    StrictReciprocal q q fwdLaw ∧
    lintegral (R ()) (fun u => ENNReal.finite (raviEstimate jDens rDens ((), u))) ≠ ENNReal.one ∧
    kl q q = ENNReal.zero ∧
    ∃ estVal : Carrier,
      HasRealIntegral fwdLaw (fun draw => neg (logIntegral draw.2.toReal)) estVal ∧
      lt estVal zero := by
  intro J R q jDens rDens fwdLaw
  have wTrue : raviWeight jDens rDens ((), true) = rationalWeight 2 (by decide +kernel) := by
    unfold raviWeight jDens rDens
    simp only [↓reduceIte]
    apply NNReal.ext
    rw [NNReal.toReal_mul, NNReal.toReal_one, one_mul, NNReal.toReal_div, NNReal.toReal_one]
    show div one (selection.ofRat (1 / 2)) = selection.ofRat 2
    rw [← ofRat_one, ← ofRat_div 1 (1 / 2)]
    exact congrArg selection.ofRat (by decide +kernel)
  have wFalse : raviWeight jDens rDens ((), false) = NNReal.zero := by
    unfold raviWeight jDens rDens
    exact NNReal.zero_mul _
  have notAC : ¬ Measure.AbsolutelyContinuous J
      (q.semiproduct R (Kernel.IsSFinite.ofMarkov fun _ => Measure.IsProbability.dirac bools true)) := by
    intro hAC
    let E : Set (Unit × Bool) := Set.singleton ((), false)
    have EMeas : (Space.product point bools).Measurable E := unitBool_measurable E
    have rhsZero : (q.semiproduct R (Kernel.IsSFinite.ofMarkov fun _ => Measure.IsProbability.dirac bools true)) E = ENNReal.zero := by
      rw [Measure.semiproduct_apply _ _ _ EMeas,
        lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
      show Measure.dirac bools true (Set.preimage (fun b => ((), b)) E) = ENNReal.zero
      exact Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable _)
        (fun h => Bool.noConfusion (congrArg Prod.snd h))
    have lhsHalf : J E = halfMass := by
      rw [Measure.prod_apply _ _ _ EMeas,
        lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
      have eqS : Set.preimage (fun b => ((), b)) E = Set.singleton false :=
        Set.ext fun b => ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
      rw [eqS]
      show fair bools true false (Set.singleton false) = halfMass
      rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
        Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
        Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
        ENNReal.zero_add, ENNReal.mul_one]
    have zeroHalf := hAC EMeas rhsZero
    rw [lhsHalf] at zeroHalf
    have bound : ENNReal.le (ENNReal.ofRat (1 / 2) (by decide +kernel))
        (ENNReal.ofRat 0 (by decide +kernel)) := by
      rw [ENNReal.ofRat_zero]; exact zeroHalf ▸ ENNReal.le_refl _
    exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)
  have JProb : Measure.IsProbability J := by
    constructor
    rw [Measure.prod_apply _ _ _ (Space.product point bools).univ,
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    exact (fair_probability bools true false).univ_eq_one
  have strictFwd : StrictReciprocal q q fwdLaw := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun _ => ENNReal.one, ENNRealMeasurable.constant point ENNReal.one,
        (Measure.withDensity_one q).symm, Measure.ae_of_forall fun _ => ENNReal.finite_ne_top NNReal.one, ?_⟩
      have restrictUniv : q.restrict (fun _ => ENNReal.one ≠ ENNReal.zero) = q := by
        have eqU : (fun _ : Unit => ENNReal.one ≠ ENNReal.zero) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => ENNReal.one_ne_zero⟩
        rw [eqU, q.restrict_univ]
      rw [restrictUniv]
      refine properlyWeighted_iff_lintegral.mpr ⟨JProb.map _ _, fun f fMeas => ?_⟩
      rw [lintegral_map _ _ _ (weighted_integrand_measurable fMeas),
        lintegral_prod _ _ _ (ENNRealMeasurable.of_measurableMap fun {_} _ => unitBool_measurable _),
        lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
        lintegral_fair bools true false (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
        lintegral_dirac _ _ fMeas]
      show ENNReal.mul halfMass (ENNReal.add
          (ENNReal.mul (ENNReal.finite (raviWeight jDens rDens ((), true))) (f ()))
          (ENNReal.mul (ENNReal.finite (raviWeight jDens rDens ((), false))) (f ()))) = f ()
      rw [wTrue, wFalse]
      show ENNReal.mul halfMass (ENNReal.add (ENNReal.mul (ENNReal.ofRat 2 (by decide +kernel)) (f ()))
          (ENNReal.mul ENNReal.zero (f ()))) = f ()
      rw [ENNReal.zero_mul, ENNReal.add_zero, ← ENNReal.mul_assoc, halfMass,
        ← ENNReal.ofRat_mul _ _ (by decide +kernel) (by decide +kernel),
        ofRat_congr (show (1 / 2 : Rat) * 2 = 1 by decide +kernel) _ (by decide +kernel),
        ENNReal.ofRat_one, ENNReal.one_mul]
    · apply Measure.ext
      intro E hE
      rw [Measure.map_apply fwdLaw Prod.fst (Space.first_measurable point nonnegativeBorel) hE,
        Measure.map_apply J _ _ (Space.first_measurable point nonnegativeBorel hE)]
      have preU : Set.preimage (fun pair : Unit × Bool => (pair.1, raviWeight jDens rDens pair))
          (Set.preimage Prod.fst E) = Set.preimage Prod.fst E := rfl
      rw [preU, Measure.prod_apply _ _ _ (Space.first_measurable point bools hE),
        lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
      by_cases hUnit : E ()
      · have preAll : Set.preimage (fun b : Bool => ((), b)) (Set.preimage Prod.fst E) = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hUnit⟩
        rw [preAll, (fair_probability bools true false).univ_eq_one,
          Measure.dirac_apply_of_mem _ _ hE hUnit]
      · have preNone : Set.preimage (fun b : Bool => ((), b)) (Set.preimage Prod.fst E) = Set.empty :=
          Set.ext fun _ => ⟨fun h => hUnit h, False.elim⟩
        rw [preNone, Measure.empty_apply, Measure.dirac_apply_of_not_mem _ _ hE hUnit]
  have revBiased : lintegral (R ()) (fun u => ENNReal.finite (raviEstimate jDens rDens ((), u))) ≠ ENNReal.one := by
    show lintegral (Measure.dirac bools true) _ ≠ ENNReal.one
    rw [lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
    have estT : raviEstimate jDens rDens ((), true) = halfWeight := by
      unfold raviEstimate jDens rDens
      simp only [↓reduceIte]
      apply NNReal.ext
      rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, div_one, mul_one]
    rw [estT]
    intro eq1
    have bound : ENNReal.le (ENNReal.ofRat 1 (by decide +kernel))
        (ENNReal.ofRat (1 / 2) (by decide +kernel)) := by
      rw [ENNReal.ofRat_one]
      exact eq1.symm ▸ ENNReal.le_refl _
    exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)
  refine ⟨notAC, strictFwd, revBiased, kl_self (Measure.IsProbability.dirac point ()).to_finite, ?_⟩
  have mapFair : fwdLaw = (fair bools true false).map (fun u => ((), raviWeight jDens rDens ((), u)))
      (MeasurableMap.from_discrete _ _) := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply J _ _ hE,
      Measure.prod_apply _ _ _ (unitBool_measurable _),
      lintegral_dirac _ _ (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
      Measure.map_apply _ _ _ hE]
    rfl
  have fairAtTrue : fair bools true false (Set.singleton true) = ENNReal.finite halfWeight := by
    rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_mem bools true (Space.discrete_measurable (Set.singleton true)) rfl,
      Measure.dirac_apply_of_not_mem bools false (Space.discrete_measurable (Set.singleton true)) (fun h => Bool.noConfusion h),
      ENNReal.add_zero, ENNReal.mul_one]
    rfl
  have fairAtFalse : fair bools true false (Set.singleton false) = ENNReal.finite halfWeight := by
    rw [fair, Measure.smul_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.add_apply_measurable _ _ (Space.discrete_measurable _),
      Measure.dirac_apply_of_not_mem bools true (Space.discrete_measurable (Set.singleton false)) (fun h => Bool.noConfusion h),
      Measure.dirac_apply_of_mem bools false (Space.discrete_measurable (Set.singleton false)) rfl,
      ENNReal.zero_add, ENNReal.mul_one]
    rfl
  have baseInt := hasRealIntegral_twoPoint fairAtTrue fairAtFalse
    (fun u => neg (logIntegral (raviWeight jDens rDens ((), u)).toReal))
  have pushedInt : HasRealIntegral fwdLaw (fun draw => neg (logIntegral draw.2.toReal))
      (add (mul halfWeight.toReal (neg (logIntegral (raviWeight jDens rDens ((), true)).toReal)))
        (mul halfWeight.toReal (neg (logIntegral (raviWeight jDens rDens ((), false)).toReal)))) := by
    rw [mapFair]
    exact HasRealIntegral.map (MeasurableMap.from_discrete _ _)
      (MeasurableMap.comp neg_measurable (MeasurableMap.comp log_measurable
        (MeasurableMap.comp weight_toReal_measurable (Space.second_measurable point nonnegativeBorel))))
      baseInt
  refine ⟨_, pushedInt, ?_⟩
  rw [wTrue, wFalse, NNReal.toReal_zero, log_of_nonpositive zero (le_refl zero), neg_zero,
    mul_zero, add_zero]
  have halfPos : lt zero halfWeight.toReal := by
    show lt zero (selection.ofRat (1 / 2))
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 (1 / 2)).mpr (by decide +kernel)
  have oneLtTwo : lt one (selection.ofRat 2) := by
    rw [← ofRat_one]; exact (ofRat_lt_iff 1 2).mpr (by decide +kernel)
  have log2Pos : lt zero (logIntegral (selection.ofRat 2)) := by
    rw [← log_one]; exact log_strict one (selection.ofRat 2) one_positive oneLtTwo
  have negLog2Neg : lt (neg (logIntegral (selection.ofRat 2))) zero := by
    have h := neg_lt_neg_iff.mpr log2Pos
    rwa [neg_zero] at h
  show lt (mul halfWeight.toReal (neg (logIntegral (selection.ofRat 2)))) zero
  have h := mul_lt_mul_positive_left negLog2Neg halfPos
  rwa [mul_zero] at h

end

end Probability.Inference.Necessity.Divergence
