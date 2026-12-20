module

public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Logarithm.Derivative
public import Probability.Analysis.Real.Calculus
public import Probability.Analysis.Real.Dominated
public import Probability.Analysis.Real.FiniteVector.Linear
public import Probability.Analysis.Real.Substitution
public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Measure.Integral.Density.Real
public import Probability.Measure.Normalization
public import Probability.Measure.Real.Pi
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
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous

public section

universe u v

/-- A sequence of real numbers has at most one limit. -/
@[trust_claim] theorem convergesTo_unique {values : Nat → Carrier} {left right : Carrier}
    (hLeft : ConvergesTo values left) (hRight : ConvergesTo values right) : left = right := by
  have small : le (abs (sub left right)) zero := by
    apply le_of_forall_lt_add
    intro epsilon positive
    rw [zero_add]
    obtain ⟨n1, close1⟩ := hLeft (half epsilon) (half_positive positive)
    obtain ⟨n2, close2⟩ := hRight (half epsilon) (half_positive positive)
    let k := max n1 n2
    have h1 := close1 k (Nat.le_max_left n1 n2)
    have h2 := close2 k (Nat.le_max_right n1 n2)
    rw [abs_sub_comm] at h1
    have tri := abs_add_le (sub left (values k)) (sub (values k) right)
    have combine : add (sub left (values k)) (sub (values k) right) = sub left right := by
      real_grind
    rw [combine] at tri
    have summed := add_lt_add h1 h2
    rw [add_half] at summed
    exact lt_of_le_of_lt tri summed
  have zeroAbs : abs (sub left right) = zero := le_antisymm small (abs_nonnegative _)
  have diffZero : sub left right = zero := abs_eq_zero_iff.mp zeroAbs
  real_grind

/-- Pointwise multiplication of an embedded real by a nonnegative weight. -/
private theorem ennreal_mul_ofReal_nonneg (w : NNReal) (x : Carrier) :
    ENNReal.mul (ENNReal.finite w) (ENNReal.ofReal x) = ENNReal.ofReal (mul w.toReal x) := by
  cases w with
  | mk val prop =>
      show ENNReal.mul (ENNReal.finite ⟨val, prop⟩) (ENNReal.ofReal x) = ENNReal.ofReal (mul val x)
      rcases le_total zero x with nonneg | nonpos
      · rw [← ENNReal.ofReal_of_nonnegative prop, ← ofReal_mul prop nonneg]
      · have prodNonpos : le (mul val x) zero := by
          have h := mul_le_mul_nonnegative_left nonpos prop
          rwa [mul_zero] at h
        rw [ENNReal.ofReal_eq_zero_iff.mpr nonpos, ENNReal.ofReal_eq_zero_iff.mpr prodNonpos,
          ENNReal.mul_zero]

/-- Converse of `HasRealIntegral.of_withDensity`: a certified integral of `w · f`
against `measure` gives the same certified integral of `f` against `measure.withDensity w`. -/
@[trust_claim] theorem hasRealIntegral_withDensity_of_mul {α : Type u} {space : Space α}
    {measure : Measure space} {density : α → NNReal}
    (densityMeasurable : ENNRealMeasurable space (fun x => ENNReal.finite (density x)))
    {integrand : α → Carrier} {value : Carrier}
    (integrandMeasurable : MeasurableMap space borel integrand)
    (weighted : HasRealIntegral measure (fun x => mul (density x).toReal (integrand x)) value) :
    HasRealIntegral (measure.withDensity (fun x => ENNReal.finite (density x))) integrand value := by
  obtain ⟨parts, same⟩ := weighted
  have posMeas : ENNRealMeasurable space (fun x => ENNReal.ofReal (integrand x)) :=
    ofReal_measurable.comp integrandMeasurable
  have negMeas : ENNRealMeasurable space (fun x => ENNReal.ofReal (neg (integrand x))) :=
    ofReal_measurable.comp (MeasurableMap.comp neg_measurable integrandMeasurable)
  have posEq : lintegral (measure.withDensity (fun x => ENNReal.finite (density x)))
        (fun x => ENNReal.ofReal (integrand x)) =
      lintegral measure (fun x => ENNReal.ofReal (mul (density x).toReal (integrand x))) := by
    rw [lintegral_withDensity measure densityMeasurable posMeas]
    exact lintegral_congr measure fun x => ennreal_mul_ofReal_nonneg (density x) (integrand x)
  have negEq : lintegral (measure.withDensity (fun x => ENNReal.finite (density x)))
        (fun x => ENNReal.ofReal (neg (integrand x))) =
      lintegral measure (fun x => ENNReal.ofReal (neg (mul (density x).toReal (integrand x)))) := by
    rw [lintegral_withDensity measure densityMeasurable negMeas]
    refine lintegral_congr measure fun x => ?_
    rw [ennreal_mul_ofReal_nonneg (density x) (neg (integrand x)), mul_neg]
  have posFin : ENNReal.Finite (lintegral (measure.withDensity (fun x => ENNReal.finite (density x)))
      (fun x => ENNReal.ofReal (integrand x))) := by
    rw [posEq]
    exact parts.positive_finite
  have negFin : ENNReal.Finite (lintegral (measure.withDensity (fun x => ENNReal.finite (density x)))
      (fun x => ENNReal.ofReal (neg (integrand x)))) := by
    rw [negEq]
    exact parts.negParts.positive_finite
  let canon := IntegralParts.canonical integrandMeasurable posFin negFin
  have canonHRI : HasRealIntegral (measure.withDensity (fun x => ENNReal.finite (density x)))
      integrand canon.value := ⟨canon, rfl⟩
  have pulledHRI : HasRealIntegral measure (fun x => mul (density x).toReal (integrand x)) canon.value :=
    (canonHRI.of_withDensity densityMeasurable).congr fun x => mul_comm (integrand x) (density x).toReal
  exact ⟨canon, pulledHRI.unique ⟨parts, same⟩⟩

/-- Density-weighted signed integration stated with a real nonnegative density `p`. -/
@[trust_claim] theorem hasRealIntegral_withDensity_ofReal_of_mul {α : Type u} {space : Space α}
    {measure : Measure space} {density : α → Carrier}
    (densityNonneg : ∀ x, le zero (density x))
    (densityMeasurable : MeasurableMap space borel density)
    {integrand : α → Carrier} {value : Carrier}
    (integrandMeasurable : MeasurableMap space borel integrand)
    (weighted : HasRealIntegral measure (fun x => mul (density x) (integrand x)) value) :
    HasRealIntegral (measure.withDensity (fun x => ENNReal.ofReal (density x))) integrand value := by
  let nn : α → NNReal := fun x => ⟨density x, densityNonneg x⟩
  have eqW : (fun x => ENNReal.ofReal (density x)) = fun x => ENNReal.finite (nn x) :=
    funext fun x => ENNReal.ofReal_of_nonnegative (densityNonneg x)
  have nnMeas : ENNRealMeasurable space (fun x => ENNReal.finite (nn x)) := by
    rw [← eqW]
    exact ofReal_measurable.comp densityMeasurable
  rw [eqW]
  exact hasRealIntegral_withDensity_of_mul nnMeas integrandMeasurable weighted

/-- Normalization of a measure preserves zero-mean certified integrals. -/
@[trust_claim] theorem hasRealIntegral_normalize_zero {α : Type u} {space : Space α}
    {measure : Measure space} (norm : Measure.IsNormalizable measure)
    {integrand : α → Carrier} (zeroIntegral : HasRealIntegral measure integrand zero) :
    HasRealIntegral (Measure.normalize measure norm) integrand zero := by
  rw [Measure.normalize_def]
  have scaled := smul_hasRealIntegral measure integrand
    (NNReal.div NNReal.one (Classical.choose (ENNReal.exists_finite_of_finite norm.finite.univ_finite)))
    zeroIntegral
  rwa [mul_zero] at scaled

/-- Product measure expressed as a kernel bind with section-pairing fibers. -/
private noncomputable def prodSectionKernel {α : Type u} {β : Type v}
    (source : Space α) (target : Space β) (right : Measure target)
    (rightFinite : Measure.SFinite right) : Kernel source (Space.product source target) where
  toFun a := right.map (fun b => (a, b))
    (Space.pair_measurable (MeasurableMap.constant target source a) (MeasurableMap.identity target))
  measurable {E} hE := by
    have eqFun : (fun a => (right.map (fun b => (a, b))
          (Space.pair_measurable (MeasurableMap.constant target source a)
            (MeasurableMap.identity target))) E) =
        fun a => right (Set.preimage (fun b => (a, b)) E) :=
      funext fun a => Measure.map_apply right (fun b => (a, b))
        (Space.pair_measurable (MeasurableMap.constant target source a) (MeasurableMap.identity target)) hE
    rw [eqFun]
    exact Kernel.section_apply_measurable (Kernel.const source right)
      (Kernel.IsSFinite.const source rightFinite) hE

private theorem prod_eq_bind_section {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    (left : Measure source) (right : Measure target) (rightFinite : Measure.SFinite right) :
    Measure.prod left right rightFinite = left.bind (prodSectionKernel source target right rightFinite) := by
  apply Measure.ext
  intro E hE
  rw [Measure.prod_apply left right rightFinite hE, Measure.bind_apply left _ hE]
  refine lintegral_congr left fun a => ?_
  exact (Measure.map_apply right (fun b => (a, b))
    (Space.pair_measurable (MeasurableMap.constant target source a) (MeasurableMap.identity target)) hE).symm

/-- Signed Fubini theorem on a product measure: if `integrand` is jointly
measurable with finite product `L¹` integral, almost every `left`-fiber has
certified integral `fiber a`, and `fiber` has certified integral `value` under
`left`, then `integrand` integrates to `value` under `Measure.prod left right`. -/
@[trust_claim] theorem hasRealIntegral_prod {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    (left : Measure source) (right : Measure target) (rightFinite : Measure.SFinite right)
    {integrand : α × β → Carrier} {fiber : α → Carrier} {value : Carrier}
    (measurable : MeasurableMap (Space.product source target) borel integrand)
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod left right rightFinite)
      (fun pair => ENNReal.ofReal (abs (integrand pair)))))
    (fibers : left.AE fun a => HasRealIntegral right (fun b => integrand (a, b)) (fiber a))
    (outer : HasRealIntegral left fiber value) :
    HasRealIntegral (Measure.prod left right rightFinite) integrand value := by
  rw [prod_eq_bind_section left right rightFinite]
  have bindSize : ENNReal.Finite (lintegral left (fun a =>
      lintegral (prodSectionKernel source target right rightFinite a)
        (fun pair => ENNReal.ofReal (abs (integrand pair))))) := by
    rw [← Measure.lintegral_bind left (prodSectionKernel source target right rightFinite)
      (abs_measurable measurable), ← prod_eq_bind_section left right rightFinite]
    exact sizeFinite
  refine hasRealIntegral_bind left (prodSectionKernel source target right rightFinite)
    measurable bindSize ?_ outer
  exact fibers.mono fun a ha => hasRealIntegral_map right (fun b => (a, b))
    (Space.pair_measurable (MeasurableMap.constant target source a) (MeasurableMap.identity target))
    measurable ha

/-- Signed Fubini vanishing corollary: if almost every right fiber integrates to
zero and the product `L¹` integral is finite, the product integral is zero. -/
@[trust_claim] theorem hasRealIntegral_prod_zero {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    (left : Measure source) (right : Measure target) (rightFinite : Measure.SFinite right)
    {integrand : α × β → Carrier}
    (measurable : MeasurableMap (Space.product source target) borel integrand)
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod left right rightFinite)
      (fun pair => ENNReal.ofReal (abs (integrand pair)))))
    (fibers : left.AE fun a => HasRealIntegral right (fun b => integrand (a, b)) zero) :
    HasRealIntegral (Measure.prod left right rightFinite) integrand zero := by
  have zeroOuter : HasRealIntegral left (fun _ => zero) zero := by
    refine HasRealIntegral.of_lintegral_ofReal (MeasurableMap.constant source borel zero)
      (fun _ => le_refl zero) (le_refl zero) ?_
    rw [ENNReal.ofReal_zero, lintegral_zero]
  exact hasRealIntegral_prod left right rightFinite measurable sizeFinite fibers zeroOuter

/-- Signed Fubini with swapped integration order: if almost every `left` slice
integrates to zero and the product `L¹` integral is finite, the product integral
is zero. -/
@[trust_claim] theorem hasRealIntegral_prod_swap_zero {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    (left : Measure source) (right : Measure target)
    (leftFinite : Measure.SFinite left) (rightFinite : Measure.SFinite right)
    {integrand : α × β → Carrier}
    (measurable : MeasurableMap (Space.product source target) borel integrand)
    (sizeFinite : ENNReal.Finite (lintegral (Measure.prod left right rightFinite)
      (fun pair => ENNReal.ofReal (abs (integrand pair)))))
    (fibers : right.AE fun b => HasRealIntegral left (fun a => integrand (a, b)) zero) :
    HasRealIntegral (Measure.prod left right rightFinite) integrand zero := by
  have swapEq : Measure.prod left right rightFinite =
      (Measure.prod right left leftFinite).map (fun p => (p.2, p.1))
        (Space.swap_measurable target source) :=
    (Measure.prod_swap rightFinite leftFinite).symm
  rw [swapEq]
  have swappedMeas : MeasurableMap (Space.product target source) borel
      (fun pair => integrand (pair.2, pair.1)) :=
    MeasurableMap.comp measurable (Space.swap_measurable target source)
  have swappedSize : ENNReal.Finite (lintegral (Measure.prod right left leftFinite)
      (fun pair => ENNReal.ofReal (abs (integrand (pair.2, pair.1))))) := by
    rw [← lintegral_map (Measure.prod right left leftFinite) (fun p => (p.2, p.1))
      (Space.swap_measurable target source) (abs_measurable measurable), ← swapEq]
    exact sizeFinite
  exact hasRealIntegral_map (Measure.prod right left leftFinite) (fun p => (p.2, p.1))
    (Space.swap_measurable target source) measurable
    (hasRealIntegral_prod_zero right left leftFinite swappedMeas swappedSize fibers)

/-- Signed Fundamental Theorem of Calculus on `(a, b]`: if `h` has continuous
Borel-measurable derivative `h'` everywhere on `ℝ`, then `h'` integrates over
`(a, b]` to `h(b) - h(a)`. -/
@[trust_claim] theorem hasRealIntegral_ioc_of_hasDerivative
    {h h' : Carrier → Carrier}
    (diff : ∀ x, HasDerivative h x (h' x))
    (cont : ∀ x, Approaches (fun d => h' (add x d)) (h' x))
    (meas : MeasurableMap borel borel h')
    {a b : Carrier} (ordered : le a b) :
    HasRealIntegral (volume.restrict (Ioc a b)) h' (sub (h b) (h a)) := by
  have lo : lt (sub a one) (sub a (half one)) := by
    have h1 := half_positive one_positive
    have h2 := add_half one
    real_grind
  have hi : lt (add b (half one)) (add b one) := by
    have h1 := half_positive one_positive
    have h2 := add_half one
    real_grind
  obtain ⟨bound, hBound⟩ := bounded_of_continuous (lower := sub a one) (upper := add b one)
    (fun pt _ _ => cont pt) lo hi
  have boundNonneg : le zero bound :=
    le_trans (abs_nonnegative (h' a)) (hBound a (by have := half_positive one_positive; real_grind)
      (by have := half_positive one_positive; real_grind))
  let shift : Carrier := add bound one
  have shiftNonneg : le zero shift := add_nonnegative boundNonneg (le_of_lt one_positive)
  let shifted : Carrier → Carrier := fun t => add (h t) (mul shift t)
  let shifted' : Carrier → Carrier := fun t => add (h' t) shift
  have shiftedDiff : ∀ t, HasDerivative shifted t (shifted' t) := fun t => by
    have hd := hasDerivative_add (diff t) (hasDerivative_smul shift (hasDerivative_identity t))
    rwa [mul_one] at hd
  have shiftedCont : ∀ t, Approaches (fun d => shifted' (add t d)) (shifted' t) := fun t =>
    approaches_add (cont t) (approaches_const shift)
  have shiftedMeas : MeasurableMap borel borel shifted' :=
    measurable_add meas (MeasurableMap.constant borel borel shift)
  have shiftedGeOne : ∀ t, lt (sub a (half one)) t → lt t (add b (half one)) →
      le one (shifted' t) := by
    intro t ht1 ht2
    have hb := (abs_le.mp (hBound t (le_of_lt ht1) (le_of_lt ht2))).1
    show le one (add (h' t) (add bound one))
    real_grind
  have shiftedNonneg : ∀ t, lt (sub a (half one)) t → lt t (add b (half one)) →
      le zero (shifted' t) := fun t ht1 ht2 =>
    le_trans (le_of_lt one_positive) (shiftedGeOne t ht1 ht2)
  have primEq := primitive_eq shiftedMeas
    (lower := sub a (half one)) (upper := add b (half one))
    (fun t _ _ => shiftedDiff t)
    (fun t _ _ => shiftedCont t)
    shiftedNonneg
    (by have := half_positive one_positive; real_grind)
    ordered
    (by have := half_positive one_positive; real_grind)
  have shiftedValNonneg : le zero (sub (shifted b) (shifted a)) := by
    by_cases eqAB : a = b
    · rw [eqAB, sub_self]; exact le_refl zero
    · have ltAB : lt a b := ⟨ordered, fun rev => eqAB (le_antisymm ordered rev)⟩
      have lowSeg : ENNReal.le (ENNReal.ofReal (sub b a)) (segment shifted' a b) := by
        have h := @lintegral_mono_ae _ borel (volume.restrict (Ioc a b))
          (fun _ => ENNReal.ofReal one)
          (fun t => ENNReal.ofReal (shifted' t))
          ((volume.ae_restrict_mem (measurable_ioc a b)).mono fun t ht =>
            ENNReal.ofReal_monotone (shiftedGeOne t
              (lt_trans (by have := half_positive one_positive; real_grind) ht.1)
              (lt_of_le_of_lt ht.2 (by have := half_positive one_positive; real_grind))))
        rwa [lintegral_const, Measure.restrict_apply_univ, volume_ioc, ENNReal.ofReal_one, ENNReal.one_mul] at h
      rw [primEq] at lowSeg
      rcases le_total zero (sub (shifted b) (shifted a)) with hpos | hneg
      · exact hpos
      · rw [ENNReal.ofReal_eq_zero_iff.mpr hneg, ENNReal.le_zero_iff, ENNReal.ofReal_eq_zero_iff] at lowSeg
        exact absurd lowSeg (not_le_of_lt (sub_positive_iff.mpr ltAB))
  have shiftedInt : HasRealIntegral (volume.restrict (Ioc a b)) shifted' (sub (shifted b) (shifted a)) := by
    have shiftedNonnegIoc : ∀ t, Ioc a b t → le zero (shifted' t) := fun t ht =>
      shiftedNonneg t
        (lt_trans (by have := half_positive one_positive; real_grind) ht.1)
        (lt_of_le_of_lt ht.2 (by have := half_positive one_positive; real_grind))
    have absShiftedMeas : MeasurableMap borel borel (fun t => abs (shifted' t)) := by
      have eqF : (fun t => abs (shifted' t)) = fun t => ENNReal.toReal (ENNReal.ofReal (abs (shifted' t))) :=
        funext fun t => (ENNReal.toReal_ofReal (abs_nonnegative (shifted' t))).symm
      rw [eqF]
      exact fun {set} hset => MeasurableMap.comp toReal_measurable (abs_measurable shiftedMeas).measurableMap hset
    have absInt : HasRealIntegral (volume.restrict (Ioc a b))
        (fun t => abs (shifted' t)) (sub (shifted b) (shifted a)) := by
      refine HasRealIntegral.of_lintegral_ofReal absShiftedMeas
        (fun t => abs_nonnegative (shifted' t)) shiftedValNonneg ?_
      rw [← primEq]
      unfold segment
      refine lintegral_congr_ae ((volume.ae_restrict_mem (measurable_ioc a b)).mono fun t ht => ?_)
      dsimp only
      rw [abs_of_nonnegative (shiftedNonnegIoc t ht)]
    exact absInt.congr_ae shiftedMeas ((volume.ae_restrict_mem (measurable_ioc a b)).mono fun t ht =>
      abs_of_nonnegative (shiftedNonnegIoc t ht))
  have constInt : HasRealIntegral (volume.restrict (Ioc a b)) (fun _ => shift) (mul shift (sub b a)) := by
    refine HasRealIntegral.of_lintegral_ofReal (MeasurableMap.constant borel borel shift)
      (fun _ => shiftNonneg) (mul_nonnegative shiftNonneg (sub_nonnegative ordered)) ?_
    rw [lintegral_const, Measure.restrict_apply_univ, volume_ioc,
      ofReal_mul shiftNonneg (sub_nonnegative ordered)]
  have diffInt := shiftedInt.sub constInt
  have valEq : sub (sub (shifted b) (shifted a)) (mul shift (sub b a)) = sub (h b) (h a) := by
    show sub (sub (add (h b) (mul shift b)) (add (h a) (mul shift a))) (mul shift (sub b a)) =
      sub (h b) (h a)
    real_grind
  rw [valEq] at diffInt
  exact diffInt.congr fun t => by
    show sub (add (h' t) shift) shift = h' t
    real_grind

/-- A real function vanishes at infinity when `|h(x)| → 0` as `|x| → ∞`. -/
@[expose] def VanishesAtInfinity (h : Carrier → Carrier) : Prop :=
  ∀ epsilon : Carrier, lt zero epsilon →
    ∃ radius : Carrier, lt zero radius ∧
      ∀ x : Carrier, lt radius (abs x) → lt (abs (h x)) epsilon

/-- Boundary-decay implies convergence to zero along `+n` and `-n`. -/
@[trust_claim] theorem vanishesAtInfinity_converges_nat {h : Carrier → Carrier}
    (decay : VanishesAtInfinity h) :
    ConvergesTo (fun n => h (selection.ofRat (n : Rat))) zero ∧
    ConvergesTo (fun n => h (neg (selection.ofRat (n : Rat)))) zero := by
  constructor
  · intro epsilon positive
    obtain ⟨R, _, hR⟩ := decay epsilon positive
    obtain ⟨N, hN⟩ := exists_nat_strict_upper R
    refine ⟨N, fun n hn => ?_⟩
    rw [sub_zero]
    apply hR
    have nonnegN : le zero (selection.ofRat (n : Rat)) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg
    rw [abs_of_nonnegative nonnegN]
    exact lt_of_lt_of_le hN (Exhaustion.ofRat_nat_le hn)
  · intro epsilon positive
    obtain ⟨R, _, hR⟩ := decay epsilon positive
    obtain ⟨N, hN⟩ := exists_nat_strict_upper R
    refine ⟨N, fun n hn => ?_⟩
    rw [sub_zero]
    apply hR
    have nonnegN : le zero (selection.ofRat (n : Rat)) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg
    rw [abs_neg, abs_of_nonnegative nonnegN]
    exact lt_of_lt_of_le hN (Exhaustion.ofRat_nat_le hn)

/-- Restricting a signed integral to a measurable subset agrees with integrating
its indicator against the ambient measure. -/
private theorem hasRealIntegral_indicator_of_restrict {α : Type u} {space : Space α}
    {measure : Measure space} {region : Set α} (regionMeas : space.Measurable region)
    {integrand : α → Carrier} {value : Carrier}
    (restricted : HasRealIntegral (measure.restrict region) integrand value) :
    HasRealIntegral measure (fun x => @ite Carrier (region x) (Classical.propDecidable _) (integrand x) zero) value := by
  classical
  obtain ⟨parts, same⟩ := restricted
  refine ⟨{ positive := fun x => if region x then parts.positive x else NNReal.zero
            negative := fun x => if region x then parts.negative x else NNReal.zero
            positive_measurable := by
              have eqInd : (fun x => ENNReal.finite (if region x then parts.positive x else NNReal.zero)) =
                  ennrealIndicator region (fun x => ENNReal.finite (parts.positive x)) := by
                funext x
                by_cases hx : region x
                · rw [ite_eq_left hx, ennrealIndicator_of_mem hx]
                · rw [ite_eq_right hx, ennrealIndicator_of_not_mem hx]; rfl
              rw [eqInd]
              exact parts.positive_measurable.indicator regionMeas
            negative_measurable := by
              have eqInd : (fun x => ENNReal.finite (if region x then parts.negative x else NNReal.zero)) =
                  ennrealIndicator region (fun x => ENNReal.finite (parts.negative x)) := by
                funext x
                by_cases hx : region x
                · rw [ite_eq_left hx, ennrealIndicator_of_mem hx]
                · rw [ite_eq_right hx, ennrealIndicator_of_not_mem hx]; rfl
              rw [eqInd]
              exact parts.negative_measurable.indicator regionMeas
            decomposition := fun x => by
              by_cases hx : region x
              · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
                exact parts.decomposition x
              · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, NNReal.toReal_zero, sub_self]
            positiveMass := parts.positiveMass
            negativeMass := parts.negativeMass
            positive_integral := by
              have eqInd : (fun x => ENNReal.finite (if region x then parts.positive x else NNReal.zero)) =
                  ennrealIndicator region (fun x => ENNReal.finite (parts.positive x)) := by
                funext x
                by_cases hx : region x
                · rw [ite_eq_left hx, ennrealIndicator_of_mem hx]
                · rw [ite_eq_right hx, ennrealIndicator_of_not_mem hx]; rfl
              rw [eqInd, lintegral_indicator measure region regionMeas]
              exact parts.positive_integral
            negative_integral := by
              have eqInd : (fun x => ENNReal.finite (if region x then parts.negative x else NNReal.zero)) =
                  ennrealIndicator region (fun x => ENNReal.finite (parts.negative x)) := by
                funext x
                by_cases hx : region x
                · rw [ite_eq_left hx, ennrealIndicator_of_mem hx]
                · rw [ite_eq_right hx, ennrealIndicator_of_not_mem hx]; rfl
              rw [eqInd, lintegral_indicator measure region regionMeas]
              exact parts.negative_integral }, same⟩

/-- 1D boundary-decay integral of a derivative: if `h` has continuous
Borel-measurable integrable derivative `h'` on `ℝ` and `h(x) → 0` as `|x| → ∞`,
then `∫ h'(x) dx = 0` against Lebesgue volume. -/
@[trust_claim] theorem hasRealIntegral_volume_derivative_zero
    {h h' : Carrier → Carrier}
    (diff : ∀ x, HasDerivative h x (h' x))
    (cont : ∀ x, Approaches (fun d => h' (add x d)) (h' x))
    (meas : MeasurableMap borel borel h')
    (sizeFinite : ENNReal.Finite (lintegral volume (fun x => ENNReal.ofReal (abs (h' x)))))
    (decay : VanishesAtInfinity h) :
    HasRealIntegral volume h' zero := by
  classical
  let cut : Nat → Carrier → Carrier := fun n x =>
    if Ioc (neg (selection.ofRat (n : Rat))) (selection.ofRat (n : Rat)) x then h' x else zero
  let vals : Nat → Carrier := fun n =>
    sub (h (selection.ofRat (n : Rat))) (h (neg (selection.ofRat (n : Rat))))
  have cutInt : ∀ n : Nat, HasRealIntegral volume (cut n) (vals n) := fun n => by
    have nonnegN : le zero (selection.ofRat (n : Rat)) := by
      rw [← ofRat_zero]; exact (ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg
    have ordered : le (neg (selection.ofRat (n : Rat))) (selection.ofRat (n : Rat)) := by
      real_grind
    exact hasRealIntegral_indicator_of_restrict
      (measurable_ioc (neg (selection.ofRat (n : Rat))) (selection.ofRat (n : Rat)))
      (hasRealIntegral_ioc_of_hasDerivative diff cont meas ordered)
  have absMeas : MeasurableMap borel borel (fun x => abs (h' x)) := by
    have eqF : (fun x => abs (h' x)) = fun x => ENNReal.toReal (ENNReal.ofReal (abs (h' x))) :=
      funext fun x => (ENNReal.toReal_ofReal (abs_nonnegative (h' x))).symm
    rw [eqF]
    exact fun {set} hset => MeasurableMap.comp toReal_measurable (abs_measurable meas).measurableMap hset
  have domInt : HasRealIntegral volume (fun x => abs (h' x))
      (ENNReal.toReal (lintegral volume (fun x => ENNReal.ofReal (abs (h' x))))) :=
    HasRealIntegral.of_lintegral_ofReal absMeas (fun x => abs_nonnegative (h' x))
      (ENNReal.toReal_nonnegative _) (ENNReal.ofReal_toReal sizeFinite).symm
  have domBound : ∀ n x, le (abs (cut n x)) (abs (h' x)) := fun n x => by
    by_cases hx : Ioc (neg (selection.ofRat (n : Rat))) (selection.ofRat (n : Rat)) x
    · show le (abs (if Ioc _ _ x then h' x else zero)) (abs (h' x))
      rw [ite_eq_left hx]; exact le_refl _
    · show le (abs (if Ioc _ _ x then h' x else zero)) (abs (h' x))
      rw [ite_eq_right hx, abs_zero]; exact abs_nonnegative _
  have pointwise : ∀ x, ConvergesTo (fun n => cut n x) (h' x) := fun x => by
    obtain ⟨N, hN⟩ := Exhaustion.line.exhausts x True.intro
    intro epsilon positive
    refine ⟨N, fun n hn => ?_⟩
    have inside : Ioc (neg (selection.ofRat (n : Rat))) (selection.ofRat (n : Rat)) x :=
      ⟨lt_of_le_of_lt (Exhaustion.line.lowerAntitone N n hn) hN.1,
       le_trans hN.2 (Exhaustion.line.upperMonotone N n hn)⟩
    show lt (abs (sub (if Ioc _ _ x then h' x else zero) (h' x))) epsilon
    rw [ite_eq_left inside, sub_self, abs_zero]
    exact positive
  obtain ⟨limitVal, hLimitInt, hConv⟩ := dominated_convergence cutInt meas domInt domBound pointwise
  obtain ⟨convPos, convNeg⟩ := vanishesAtInfinity_converges_nat decay
  have valsConvZero : ConvergesTo vals zero := by
    intro epsilon positive
    obtain ⟨n1, h1⟩ := convPos (half epsilon) (half_positive positive)
    obtain ⟨n2, h2⟩ := convNeg (half epsilon) (half_positive positive)
    refine ⟨max n1 n2, fun n hn => ?_⟩
    have c1 := h1 n (Nat.le_trans (Nat.le_max_left n1 n2) hn)
    have c2 := h2 n (Nat.le_trans (Nat.le_max_right n1 n2) hn)
    rw [sub_zero] at c1 c2 ⊢
    have tri := abs_add_le (h (selection.ofRat (n : Rat)))
      (neg (h (neg (selection.ofRat (n : Rat)))))
    rw [← sub_eq_add_neg, abs_neg] at tri
    have summed := add_lt_add c1 c2
    rw [add_half] at summed
    exact lt_of_le_of_lt tri summed
  have eqZero : limitVal = zero := convergesTo_unique hConv valsConvZero
  rwa [eqZero] at hLimitInt

/-- The gradient of the log density (`s(x) = p̃'(x) / p̃(x)`) for a 1D
unnormalized posterior density `p̃`, pointing toward higher-probability regions
without requiring the unknown normalizing constant `Z`.

Because any positive scaling factor cancels in `p̃'(x) / p̃(x)`
(`scoreOfDensity1D_scale_invariant`), the score function enables score-based
goodness-of-fit diagnostics such as Kernelized Stein Discrepancy (KSD). -/
@[expose] noncomputable def scoreOfDensity1D (pTilde pTilde' : Carrier → Carrier) (x : Carrier) :
    Carrier :=
  div (pTilde' x) (pTilde x)

/-- Differentiating `log p̃` recovers `p̃' / p̃`. -/
@[trust_claim] theorem hasDerivative_log_density1D {pTilde pTilde' : Carrier → Carrier}
    {x : Carrier} (pos : lt zero (pTilde x)) (diff : HasDerivative pTilde x (pTilde' x)) :
    HasDerivative (fun y => logIntegral (pTilde y)) x (scoreOfDensity1D pTilde pTilde' x) := by
  have comp := hasDerivative_comp (hasDerivative_log pos) diff
  have eqMul : mul (inverse (pTilde x)) (pTilde' x) = scoreOfDensity1D pTilde pTilde' x := by
    unfold scoreOfDensity1D
    rw [div_eq_mul_inverse, mul_comm]
  rwa [eqMul] at comp

/-- Scaling an unnormalized 1D density by any positive constant leaves its score
identically unchanged (normalizing constant cancellation). -/
@[trust_claim] theorem scoreOfDensity1D_scale_invariant {pTilde pTilde' : Carrier → Carrier}
    {c x : Carrier} (cPos : lt zero c) :
    scoreOfDensity1D (fun y => mul c (pTilde y)) (fun y => mul c (pTilde' y)) x =
      scoreOfDensity1D pTilde pTilde' x := by
  unfold scoreOfDensity1D
  have cNe : c ≠ zero := nonzero_of_positive cPos
  by_cases p0 : pTilde x = zero
  · dsimp only
    rw [p0, mul_zero, div_zero, div_zero]
  · rw [div_eq_mul_inverse, div_eq_mul_inverse, inverse_mul cNe p0]
    calc
      mul (mul c (pTilde' x)) (mul (inverse c) (inverse (pTilde x)))
          = mul (mul c (inverse c)) (mul (pTilde' x) (inverse (pTilde x))) := by real_grind
      _ = mul one (mul (pTilde' x) (inverse (pTilde x))) := by rw [mul_inverse_cancel cNe]
      _ = mul (pTilde' x) (inverse (pTilde x)) := one_mul _

/-- Applies the 1D Langevin Stein operator `(𝒯_p φ)(x) = s_p(x) φ(x) + φ'(x)` to
a test function `φ`, turning any test function with vanishing boundary tails
into a mean-zero diagnostic under the true target `p`.

Depends only on the unnormalized score `s_p = (log p̃)'`, allowing calibration
checks against intractable posteriors without knowing the normalizing constant. -/
@[expose] noncomputable def steinOp1D (score φ φ' : Carrier → Carrier) (x : Carrier) : Carrier :=
  add (mul (score x) (φ x)) (φ' x)

/-- Product-rule expansion of `(p̃ · φ)' = p̃ · 𝒯_p φ` directly from `(log p̃)' = score`. -/
@[trust_claim] theorem hasDerivative_density_mul_test1D {pTilde score φ φ' : Carrier → Carrier}
    (pPos : ∀ x, lt zero (pTilde x))
    (logDiff : ∀ x, HasDerivative (fun y => logIntegral (pTilde y)) x (score x))
    (φDiff : ∀ x, HasDerivative φ x (φ' x)) (x : Carrier) :
    HasDerivative (fun y => mul (pTilde y) (φ y)) x (mul (pTilde x) (steinOp1D score φ φ' x)) := by
  have pDiff : HasDerivative pTilde x (mul (pTilde x) (score x)) := by
    have comp := hasDerivative_comp (outer := exp) (inner := fun y => logIntegral (pTilde y))
      (hasDerivative_exp (logIntegral (pTilde x))) (logDiff x)
    have eqP : (fun y => exp (logIntegral (pTilde y))) = pTilde :=
      funext fun y => exp_log (pTilde y) (pPos y)
    rw [eqP, exp_log (pTilde x) (pPos x)] at comp
    exact comp
  have prod := hasDerivative_mul pDiff (φDiff x)
  have alg : add (mul (mul (pTilde x) (score x)) (φ x)) (mul (pTilde x) (φ' x)) =
      mul (pTilde x) (steinOp1D score φ φ' x) := by
    unfold steinOp1D
    real_grind
  rwa [alg] at prod

/-- 1D unnormalized boundary-decay Stein integration by parts:
`∫ (s_p(x) φ(x) + φ'(x)) p̃(x) dx = 0`. -/
@[trust_claim] theorem stein_identity_1D {pTilde score φ φ' : Carrier → Carrier}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap borel borel pTilde)
    (logDiff : ∀ x, HasDerivative (fun y => logIntegral (pTilde y)) x (score x))
    (φDiff : ∀ x, HasDerivative φ x (φ' x))
    (opMeas : MeasurableMap borel borel (steinOp1D score φ φ'))
    (derivCont : ∀ x, Approaches (fun d => mul (pTilde (add x d)) (steinOp1D score φ φ' (add x d)))
      (mul (pTilde x) (steinOp1D score φ φ' x)))
    (sizeFinite : ENNReal.Finite (lintegral volume (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x) (steinOp1D score φ φ' x))))))
    (decay : VanishesAtInfinity (fun x => mul (pTilde x) (φ x))) :
    HasRealIntegral (volume.withDensity (fun x => ENNReal.ofReal (pTilde x)))
      (steinOp1D score φ φ') zero := by
  have volZero : HasRealIntegral volume (fun x => mul (pTilde x) (steinOp1D score φ φ' x)) zero :=
    hasRealIntegral_volume_derivative_zero
      (hasDerivative_density_mul_test1D pPos logDiff φDiff)
      derivCont (measurable_mul pMeas opMeas) sizeFinite decay
  exact hasRealIntegral_withDensity_ofReal_of_mul (fun x => le_of_lt (pPos x)) pMeas opMeas volZero

/-- Foundation of Stein goodness-of-fit testing in 1D: for samples drawn from the
true normalized posterior `p = normalize (p̃ · λ)`, the expected value of the
Stein operator applied to any smooth test function `φ` with decaying tails is
identically `0`, even though the operator evaluates only the unnormalized score
`s_p = (log p̃)'`.

Requires strictly positive measurable `p̃`, normalizability of `p̃ · λ`,
differentiability of `log p̃` and `φ`, continuity and integrability of
`p̃ · 𝒯_p φ`, and `VanishesAtInfinity (p̃ · φ)`. -/
@[trust_claim] theorem stein_identity_1D_normalized {pTilde score φ φ' : Carrier → Carrier}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap borel borel pTilde)
    (norm : Measure.IsNormalizable (volume.withDensity (fun x => ENNReal.ofReal (pTilde x))))
    (logDiff : ∀ x, HasDerivative (fun y => logIntegral (pTilde y)) x (score x))
    (φDiff : ∀ x, HasDerivative φ x (φ' x))
    (opMeas : MeasurableMap borel borel (steinOp1D score φ φ'))
    (derivCont : ∀ x, Approaches (fun d => mul (pTilde (add x d)) (steinOp1D score φ φ' (add x d)))
      (mul (pTilde x) (steinOp1D score φ φ' x)))
    (sizeFinite : ENNReal.Finite (lintegral volume (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x) (steinOp1D score φ φ' x))))))
    (decay : VanishesAtInfinity (fun x => mul (pTilde x) (φ x))) :
    HasRealIntegral (Measure.normalize (volume.withDensity (fun x => ENNReal.ofReal (pTilde x))) norm)
      (steinOp1D score φ φ') zero :=
  hasRealIntegral_normalize_zero norm
    (stein_identity_1D pPos pMeas logDiff φDiff opMeas derivCont sizeFinite decay)

/-- Sum of coordinates of a vector in `Fin d → Carrier`. -/
@[expose] noncomputable def finSum : {d : Nat} → (Fin d → Carrier) → Carrier
  | 0, _ => zero
  | d + 1, v => add (finSum (fun i : Fin d => v i.castSucc)) (v (Fin.last d))

/-- `finSum` equals `dotVector` against the all-ones vector. -/
@[trust_claim] theorem finSum_eq_dotVector : {d : Nat} → (v : Fin d → Carrier) →
    finSum v = FiniteVector.dotVector v (fun _ => one)
  | 0, _ => rfl
  | d + 1, v => by
      show add (finSum (fun i : Fin d => v i.castSucc)) (v (Fin.last d)) =
        add (FiniteVector.dotVector (fun i : Fin d => v i.castSucc) (fun _ => one))
          (mul (v (Fin.last d)) one)
      rw [finSum_eq_dotVector, mul_one]

/-- `finSum` distributes over coordinatewise addition. -/
@[trust_claim] theorem finSum_add : {d : Nat} → (u v : Fin d → Carrier) →
    finSum (fun i => add (u i) (v i)) = add (finSum u) (finSum v)
  | 0, _, _ => (add_zero zero).symm
  | d + 1, u, v => by
      show add (finSum (fun i : Fin d => add (u i.castSucc) (v i.castSucc)))
          (add (u (Fin.last d)) (v (Fin.last d))) =
        add (add (finSum (fun i : Fin d => u i.castSucc)) (u (Fin.last d)))
          (add (finSum (fun i : Fin d => v i.castSucc)) (v (Fin.last d)))
      rw [finSum_add]
      real_grind

/-- `finSum` factors out a scalar constant. -/
@[trust_claim] theorem finSum_smul : {d : Nat} → (c : Carrier) → (v : Fin d → Carrier) →
    finSum (fun i => mul c (v i)) = mul c (finSum v)
  | 0, c, _ => (mul_zero c).symm
  | d + 1, c, v => by
      show add (finSum (fun i : Fin d => mul c (v i.castSucc))) (mul c (v (Fin.last d))) =
        mul c (add (finSum (fun i : Fin d => v i.castSucc)) (v (Fin.last d)))
      rw [finSum_smul, mul_add]

/-- `finSum` of zeros is zero. -/
@[trust_claim] theorem finSum_zero : {d : Nat} → finSum (fun _ : Fin d => zero) = zero
  | 0 => rfl
  | d + 1 => by
      show add (finSum (fun _ : Fin d => zero)) zero = zero
      rw [finSum_zero, add_zero]

/-- `finSum` is nonnegative when every entry is nonnegative. -/
@[trust_claim] theorem finSum_nonneg : {d : Nat} → {v : Fin d → Carrier} →
    (∀ i, le zero (v i)) → le zero (finSum v)
  | 0, _, _ => le_refl zero
  | d + 1, _, hv => add_nonnegative (finSum_nonneg (fun i => hv i.castSucc)) (hv (Fin.last d))

/-- `finSum` is monotone under pointwise inequalities. -/
@[trust_claim] theorem finSum_mono : {d : Nat} → {u v : Fin d → Carrier} →
    (∀ i, le (u i) (v i)) → le (finSum u) (finSum v)
  | 0, _, _, _ => le_refl zero
  | d + 1, _, _, h => add_le_add (finSum_mono (fun i => h i.castSucc)) (h (Fin.last d))

/-- `finSum` commutes with `HasRealIntegral` on any measure (even infinite, via `zero` at `d = 0`). -/
@[trust_claim] theorem hasRealIntegral_finSum {α : Type u} {space : Space α}
    {measure : Measure space} :
    {d : Nat} → {f : Fin d → α → Carrier} → {vals : Fin d → Carrier} →
    (∀ i, HasRealIntegral measure (f i) (vals i)) →
    HasRealIntegral measure (fun x => finSum (fun i => f i x)) (finSum vals)
  | 0, _, _, _ => by
      refine HasRealIntegral.of_lintegral_ofReal (MeasurableMap.constant space borel zero)
        (fun _ => le_refl zero) (le_refl zero) ?_
      show lintegral measure (fun _ => ENNReal.ofReal zero) = ENNReal.ofReal zero
      rw [ENNReal.ofReal_zero, lintegral_zero]
  | d + 1, f, vals, hf =>
      (hasRealIntegral_finSum (fun i : Fin d => hf i.castSucc)).add (hf (Fin.last d))

/-- `finSum` of measurable real functions is measurable. -/
@[trust_claim] theorem measurable_finSum {α : Type u} {space : Space α} :
    {d : Nat} → {f : Fin d → α → Carrier} →
    (∀ i, MeasurableMap space borel (f i)) →
    MeasurableMap space borel (fun x => finSum (fun i => f i x))
  | 0, _, _ => MeasurableMap.constant space borel zero
  | d + 1, _, hf => measurable_add (measurable_finSum (fun i : Fin d => hf i.castSucc)) (hf (Fin.last d))

/-- Squared Euclidean norm `‖v‖² = ∑_i v_i²`. -/
@[expose] noncomputable def sqNorm {d : Nat} (v : Fin d → Carrier) : Carrier :=
  FiniteVector.dotVector v v

/-- Squared Euclidean norm is always nonnegative. -/
@[trust_claim] theorem sqNorm_nonneg : {d : Nat} → (v : Fin d → Carrier) → le zero (sqNorm v)
  | 0, _ => le_refl zero
  | d + 1, v =>
      add_nonnegative (sqNorm_nonneg (fun i : Fin d => v i.castSucc))
        (mul_self_nonnegative (v (Fin.last d)))

/-- Replace coordinate `i` of `x : Fin d → Carrier` with `t`. -/
@[expose] def updateCoord {d : Nat} (x : Fin d → Carrier) (i : Fin d) (t : Carrier) :
    Fin d → Carrier :=
  fun j => if j = i then t else x j

@[trust_claim] theorem updateCoord_self {d : Nat} (x : Fin d → Carrier) (i : Fin d) (t : Carrier) :
    updateCoord x i t i = t :=
  ite_eq_left rfl

@[trust_claim] theorem updateCoord_ne {d : Nat} (x : Fin d → Carrier) {i j : Fin d} (hne : j ≠ i) (t : Carrier) :
    updateCoord x i t j = x j :=
  ite_eq_right hne

@[trust_claim] theorem updateCoord_id {d : Nat} (x : Fin d → Carrier) (i : Fin d) :
    updateCoord x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst h; exact updateCoord_self x j (x j)
  · exact updateCoord_ne x h (x i)

@[trust_claim] theorem updateCoord_updateCoord {d : Nat} (x : Fin d → Carrier) (i : Fin d) (s t : Carrier) :
    updateCoord (updateCoord x i s) i t = updateCoord x i t := by
  funext j
  by_cases h : j = i
  · subst h; simp only [updateCoord, ↓reduceIte]
  · simp only [updateCoord, ite_eq_right h]

/-- `updateCoord` on a `laneInsert` point simply replaces the inserted coordinate. -/
@[trust_claim] theorem updateCoord_laneInsert {m : Nat} (i : Fin (m + 1)) (s t : Carrier)
    (rest : Fin m → Carrier) :
    updateCoord (Kernel.laneInsert i (s, rest)) i t = Kernel.laneInsert i (t, rest) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [updateCoord_self, Kernel.laneInsert_self]
  · rw [updateCoord_ne _ h]
    unfold Kernel.laneInsert Kernel.laneOther
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceDIte]
    · have hgt : i.val < j.val := by
        have hne : j.val ≠ i.val := fun eq => h (Fin.ext eq)
        omega
      simp only [hlt, hgt, ↓reduceDIte]

/-- Partial derivative of `f : (Fin d → Carrier) → Carrier` along coordinate `i` at `x`. -/
@[expose] def HasPartialDerivative {d : Nat} (f : (Fin d → Carrier) → Carrier)
    (x : Fin d → Carrier) (i : Fin d) (df : Carrier) : Prop :=
  HasDerivative (fun t => f (updateCoord x i t)) (x i) df

/-- Partial derivatives are unique. -/
@[trust_claim] theorem HasPartialDerivative.unique {d : Nat} {f : (Fin d → Carrier) → Carrier}
    {x : Fin d → Carrier} {i : Fin d} {df₁ df₂ : Carrier}
    (h1 : HasPartialDerivative f x i df₁) (h2 : HasPartialDerivative f x i df₂) : df₁ = df₂ :=
  HasDerivative.unique h1 h2

/-- Coordinate partial derivative of a `laneInsert` slice equals `HasDerivative`
along the inserted variable. -/
@[trust_claim] theorem hasDerivative_laneInsert_of_partial {m : Nat} {f : (Fin (m + 1) → Carrier) → Carrier}
    {df : (Fin (m + 1) → Carrier) → Carrier} {i : Fin (m + 1)}
    (hPart : ∀ x, HasPartialDerivative f x i (df x)) (rest : Fin m → Carrier) (t : Carrier) :
    HasDerivative (fun u => f (Kernel.laneInsert i (u, rest))) t
      (df (Kernel.laneInsert i (t, rest))) := by
  have hp := hPart (Kernel.laneInsert i (t, rest))
  unfold HasPartialDerivative at hp
  rw [Kernel.laneInsert_self] at hp
  have eqFun : (fun u => f (updateCoord (Kernel.laneInsert i (t, rest)) i u)) =
      fun u => f (Kernel.laneInsert i (u, rest)) :=
    funext fun u => congrArg f (updateCoord_laneInsert i t u rest)
  rwa [eqFun] at hp

/-- Multivariate Langevin Stein operator `(𝒯_p φ)(x) = ⟨s_p(x), φ(x)⟩ + div φ(x)`,
depending only on the unnormalized score `s_p = ∇ log p̃`. -/
@[expose] noncomputable def steinOp {d : Nat}
    (score φ dφ : (Fin d → Carrier) → (Fin d → Carrier)) (x : Fin d → Carrier) : Carrier :=
  add (FiniteVector.dotVector (score x) (φ x)) (finSum (dφ x))

private theorem dot_eq_finSum : {d : Nat} → (u v : Fin d → Carrier) →
    FiniteVector.dotVector u v = finSum (fun i => mul (u i) (v i))
  | 0, _, _ => rfl
  | d + 1, u, v => by
      show add (FiniteVector.dotVector (fun i : Fin d => u i.castSucc) (fun i => v i.castSucc))
          (mul (u (Fin.last d)) (v (Fin.last d))) =
        add (finSum (fun i : Fin d => mul (u i.castSucc) (v i.castSucc)))
          (mul (u (Fin.last d)) (v (Fin.last d)))
      rw [dot_eq_finSum]

/-- Coordinatewise decomposition `𝒯_p φ = ∑_i (s_i φ_i + ∂_i φ_i)`. -/
@[trust_claim] theorem steinOp_eq_finSum {d : Nat}
    (score φ dφ : (Fin d → Carrier) → (Fin d → Carrier)) (x : Fin d → Carrier) :
    steinOp score φ dφ x = finSum (fun i => add (mul (score x i) (φ x i)) (dφ x i)) := by
  unfold steinOp
  rw [dot_eq_finSum (score x) (φ x), ← finSum_add]

/-- Unnormalized multivariate score `s_i(x) = (∂_i p̃)(x) / p̃(x)`. -/
@[expose] noncomputable def scoreOfDensity {d : Nat}
    (pTilde : (Fin d → Carrier) → Carrier)
    (gradPTilde : (Fin d → Carrier) → (Fin d → Carrier))
    (x : Fin d → Carrier) (i : Fin d) : Carrier :=
  div (gradPTilde x i) (pTilde x)

/-- Differentiating `log p̃` along coordinate `i` yields `(∂_i p̃) / p̃`. -/
@[trust_claim] theorem hasPartialDerivative_log_density {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {gradPTilde : (Fin d → Carrier) → (Fin d → Carrier)}
    {x : Fin d → Carrier} {i : Fin d}
    (pos : lt zero (pTilde x))
    (diff : HasPartialDerivative pTilde x i (gradPTilde x i)) :
    HasPartialDerivative (fun y => logIntegral (pTilde y)) x i
      (scoreOfDensity pTilde gradPTilde x i) := by
  have posU : lt zero (pTilde (updateCoord x i (x i))) := by
    rw [updateCoord_id]; exact pos
  have h := hasDerivative_log_density1D
    (pTilde := fun t => pTilde (updateCoord x i t)) (pTilde' := fun _ => gradPTilde x i) posU diff
  unfold scoreOfDensity1D at h
  dsimp only at h
  rw [updateCoord_id] at h
  exact h

/-- Scaling an unnormalized multivariate density by any positive constant `c > 0`
leaves its score identically unchanged. -/
@[trust_claim] theorem scoreOfDensity_scale_invariant {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {gradPTilde : (Fin d → Carrier) → (Fin d → Carrier)}
    {c : Carrier} (cPos : lt zero c) (x : Fin d → Carrier) (i : Fin d) :
    scoreOfDensity (fun y => mul c (pTilde y)) (fun y j => mul c (gradPTilde y j)) x i =
      scoreOfDensity pTilde gradPTilde x i :=
  scoreOfDensity1D_scale_invariant (pTilde := fun _ => pTilde x) (pTilde' := fun _ => gradPTilde x i) (x := zero) cPos

/-- Coordinatewise factorization of `volumePi (m + 1)` at any coordinate `i`. -/
@[trust_claim] theorem volumePi_eq_map_laneInsert (m : Nat) (i : Fin (m + 1)) :
    volumePi (m + 1) =
      (Measure.prod volume (volumePi m) (volumePiSFinite m)).map
        (Kernel.laneInsert i) (Kernel.laneInsert_measurable i) := by
  have hFin := finProduct_const_volume (Space.discrete Unit) (m + 1) ()
  have hSplit := Kernel.finProduct_split m
    (fun _ : Fin (m + 1) => Kernel.const (Space.discrete Unit) volume)
    (fun _ : Fin (m + 1) => Kernel.IsSFinite.const (Space.discrete Unit) volumeSFinite) i ()
  have hTail : Kernel.finProduct m
      (fun position => Kernel.const (Space.discrete Unit) volume)
      (fun position => Kernel.IsSFinite.const (Space.discrete Unit) volumeSFinite) () =
      volumePi m :=
    finProduct_const_volume (Space.discrete Unit) m ()
  have hProd : Measure.prod volume
      (Kernel.finProduct m (fun position => Kernel.const (Space.discrete Unit) volume)
        (fun position => Kernel.IsSFinite.const (Space.discrete Unit) volumeSFinite) ())
      ((Kernel.IsSFinite.finProduct m (fun position => Kernel.const (Space.discrete Unit) volume)
        (fun position => Kernel.IsSFinite.const (Space.discrete Unit) volumeSFinite)).measure ()) =
      Measure.prod volume (volumePi m) (volumePiSFinite m) :=
    Measure.prod_congr_right volume _ (volumePiSFinite m) hTail
  calc
    volumePi (m + 1)
        = (volumePi (m + 1)).map (fun table => table) (MeasurableMap.identity _) :=
          (Measure.map_id _).symm
    _ = (volumePi (m + 1)).map (fun table => Kernel.laneInsert i (Kernel.laneSplit i table))
          (MeasurableMap.comp (Kernel.laneInsert_measurable i) (Kernel.laneSplit_measurable i)) :=
          Measure.map_congr_function _ _ _ (funext fun table => (Kernel.laneInsert_split i table).symm)
    _ = ((volumePi (m + 1)).map (Kernel.laneSplit i) (Kernel.laneSplit_measurable i)).map
          (Kernel.laneInsert i) (Kernel.laneInsert_measurable i) :=
          (Measure.map_comp _ _ _ _ _).symm
    _ = (Measure.prod volume (volumePi m) (volumePiSFinite m)).map
          (Kernel.laneInsert i) (Kernel.laneInsert_measurable i) := by
          rw [← hFin, hSplit]
          exact congrArg (fun μ => μ.map (Kernel.laneInsert i) (Kernel.laneInsert_measurable i)) hProd

/-- Coordinatewise Fubini vanishing on `volumePi (m + 1)`: if an integrable
measurable function `F` integrates to zero along coordinate `i` for almost every
remaining vector `rest`, then `∫ F d(volumePi (m + 1)) = 0`. -/
@[trust_claim] theorem hasRealIntegral_volumePi_coord_zero {m : Nat} (i : Fin (m + 1))
    {F : (Fin (m + 1) → Carrier) → Carrier}
    (meas : MeasurableMap (Space.pi fun _ : Fin (m + 1) => borel) borel F)
    (sizeFinite : ENNReal.Finite (lintegral (volumePi (m + 1))
      (fun x => ENNReal.ofReal (abs (F x)))))
    (slices : (volumePi m).AE fun rest =>
      HasRealIntegral volume (fun t => F (Kernel.laneInsert i (t, rest))) zero) :
    HasRealIntegral (volumePi (m + 1)) F zero := by
  rw [volumePi_eq_map_laneInsert m i]
  have compMeas : MeasurableMap
      (Space.product borel (Space.pi fun _ : Fin m => borel)) borel
      (fun pair => F (Kernel.laneInsert i pair)) :=
    MeasurableMap.comp meas (Kernel.laneInsert_measurable i)
  have prodSize : ENNReal.Finite (lintegral (Measure.prod volume (volumePi m) (volumePiSFinite m))
      (fun pair => ENNReal.ofReal (abs (F (Kernel.laneInsert i pair))))) := by
    rw [← lintegral_map (Measure.prod volume (volumePi m) (volumePiSFinite m))
      (Kernel.laneInsert i) (Kernel.laneInsert_measurable i) (abs_measurable meas),
      ← volumePi_eq_map_laneInsert m i]
    exact sizeFinite
  exact hasRealIntegral_map (Measure.prod volume (volumePi m) (volumePiSFinite m))
    (Kernel.laneInsert i) (Kernel.laneInsert_measurable i) meas
    (hasRealIntegral_prod_swap_zero volume (volumePi m) volumeSFinite (volumePiSFinite m)
      compMeas prodSize slices)

/-- Multivariate unnormalized boundary-decay Stein integration by parts on `ℝ^d`:
for a positive differentiable density `p̃` with score `s_p = ∇ log p̃` and test
vector field `φ` with coordinatewise boundary decay `lim_{|x_i|→∞} p̃(x) φ_i(x) = 0`,
`∫ (⟨s_p(x), φ(x)⟩ + div φ(x)) p̃(x) dx = 0`. -/
@[trust_claim] theorem stein_identity {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {score φ dφ : (Fin d → Carrier) → (Fin d → Carrier)}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel pTilde)
    (logDiff : ∀ x i, HasPartialDerivative (fun y => logIntegral (pTilde y)) x i (score x i))
    (φDiff : ∀ x i, HasPartialDerivative (fun y => φ y i) x i (dφ x i))
    (coordOpMeas : ∀ i, MeasurableMap (Space.pi fun _ : Fin d => borel) borel
      (fun x => add (mul (score x i) (φ x i)) (dφ x i)))
    (coordDerivCont : ∀ x i, Approaches
      (fun h => mul (pTilde (updateCoord x i (add (x i) h)))
        (add (mul (score (updateCoord x i (add (x i) h)) i) (φ (updateCoord x i (add (x i) h)) i))
          (dφ (updateCoord x i (add (x i) h)) i)))
      (mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i))))
    (coordSizeFinite : ∀ i, ENNReal.Finite (lintegral (volumePi d) (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i)))))))
    (coordDecay : ∀ x i, VanishesAtInfinity (fun t => mul (pTilde (updateCoord x i t)) (φ (updateCoord x i t) i))) :
    HasRealIntegral ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x)))
      (steinOp score φ dφ) zero := by
  have coordVolZero : ∀ i : Fin d, HasRealIntegral (volumePi d)
      (fun x => mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i))) zero := by
    cases d with
    | zero => intro i; exact i.elim0
    | succ m =>
        intro i
        have FMeas : MeasurableMap (Space.pi fun _ : Fin (m + 1) => borel) borel
            (fun x => mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i))) :=
          measurable_mul pMeas (coordOpMeas i)
        refine hasRealIntegral_volumePi_coord_zero i FMeas (coordSizeFinite i) ?_
        have sliceSizeAE : (volumePi m).AE fun rest =>
            ENNReal.Finite (lintegral volume (fun t =>
              ENNReal.ofReal (abs (mul (pTilde (Kernel.laneInsert i (t, rest)))
                (add (mul (score (Kernel.laneInsert i (t, rest)) i)
                  (φ (Kernel.laneInsert i (t, rest)) i))
                  (dφ (Kernel.laneInsert i (t, rest)) i)))))) := by
          have prodFin : ENNReal.Finite (lintegral (Measure.prod (volumePi m) volume volumeSFinite)
              (fun pair => ENNReal.ofReal (abs (mul (pTilde (Kernel.laneInsert i (pair.2, pair.1)))
                (add (mul (score (Kernel.laneInsert i (pair.2, pair.1)) i)
                  (φ (Kernel.laneInsert i (pair.2, pair.1)) i))
                  (dφ (Kernel.laneInsert i (pair.2, pair.1)) i)))))) := by
            have swapEq : volumePi (m + 1) =
                (Measure.prod (volumePi m) volume volumeSFinite).map
                  (fun pair => Kernel.laneInsert i (pair.2, pair.1))
                  (MeasurableMap.comp (Kernel.laneInsert_measurable i)
                    (Space.swap_measurable (Space.pi fun _ : Fin m => borel) borel)) := by
              rw [volumePi_eq_map_laneInsert m i,
                ← Measure.prod_swap (volumePiSFinite m) volumeSFinite, Measure.map_comp]
            rw [← lintegral_map (Measure.prod (volumePi m) volume volumeSFinite)
              (fun pair => Kernel.laneInsert i (pair.2, pair.1))
              (MeasurableMap.comp (Kernel.laneInsert_measurable i)
                (Space.swap_measurable (Space.pi fun _ : Fin m => borel) borel))
              (abs_measurable FMeas), ← swapEq]
            exact coordSizeFinite i
          have jointMeas : ENNRealMeasurable
              (Space.product (Space.pi fun _ : Fin m => borel) borel)
              (fun pair => ENNReal.ofReal (abs (mul (pTilde (Kernel.laneInsert i (pair.2, pair.1)))
                (add (mul (score (Kernel.laneInsert i (pair.2, pair.1)) i)
                  (φ (Kernel.laneInsert i (pair.2, pair.1)) i))
                  (dφ (Kernel.laneInsert i (pair.2, pair.1)) i))))) :=
            abs_measurable (MeasurableMap.comp FMeas
              (MeasurableMap.comp (Kernel.laneInsert_measurable i)
                (Space.swap_measurable (Space.pi fun _ : Fin m => borel) borel)))
          rw [lintegral_prod (volumePi m) volume volumeSFinite jointMeas] at prodFin
          exact ae_finite_of_lintegral_finite (volumePi m)
            (Kernel.lintegral_measurable_joint (Kernel.const (Space.pi fun _ : Fin m => borel) volume)
              (Kernel.IsSFinite.const (Space.pi fun _ : Fin m => borel) volumeSFinite) jointMeas)
            prodFin
        exact sliceSizeAE.mono fun rest sliceFin => by
          let p1 : Carrier → Carrier := fun t => pTilde (Kernel.laneInsert i (t, rest))
          let s1 : Carrier → Carrier := fun t => score (Kernel.laneInsert i (t, rest)) i
          let φ1 : Carrier → Carrier := fun t => φ (Kernel.laneInsert i (t, rest)) i
          let dφ1 : Carrier → Carrier := fun t => dφ (Kernel.laneInsert i (t, rest)) i
          have laneSliceMeas : MeasurableMap borel (Space.pi fun _ : Fin (m + 1) => borel)
              (fun t => Kernel.laneInsert i (t, rest)) :=
            MeasurableMap.comp (Kernel.laneInsert_measurable i)
              (Space.pair_measurable (MeasurableMap.identity borel)
                (MeasurableMap.constant borel (Space.pi fun _ : Fin m => borel) rest))
          have hDiff : ∀ t, HasDerivative (fun u => mul (p1 u) (φ1 u)) t
              (mul (p1 t) (steinOp1D s1 φ1 dφ1 t)) :=
            hasDerivative_density_mul_test1D
              (fun t => pPos (Kernel.laneInsert i (t, rest)))
              (hasDerivative_laneInsert_of_partial (fun x => logDiff x i) rest)
              (hasDerivative_laneInsert_of_partial (fun x => φDiff x i) rest)
          have hCont : ∀ t, Approaches
              (fun h => mul (p1 (add t h)) (steinOp1D s1 φ1 dφ1 (add t h)))
              (mul (p1 t) (steinOp1D s1 φ1 dφ1 t)) := fun t => by
            have hc := coordDerivCont (Kernel.laneInsert i (t, rest)) i
            rw [Kernel.laneInsert_self] at hc
            have eqF : (fun h => mul (pTilde (updateCoord (Kernel.laneInsert i (t, rest)) i (add t h)))
                  (add (mul (score (updateCoord (Kernel.laneInsert i (t, rest)) i (add t h)) i)
                    (φ (updateCoord (Kernel.laneInsert i (t, rest)) i (add t h)) i))
                    (dφ (updateCoord (Kernel.laneInsert i (t, rest)) i (add t h)) i))) =
                fun h => mul (p1 (add t h)) (steinOp1D s1 φ1 dφ1 (add t h)) :=
              funext fun h => by
                rw [updateCoord_laneInsert i t (add t h) rest]
                rfl
            rw [eqF] at hc
            exact hc
          have hDecay : VanishesAtInfinity (fun t => mul (p1 t) (φ1 t)) := by
            have hd := coordDecay (Kernel.laneInsert i (zero, rest)) i
            have eqF : (fun t => mul (pTilde (updateCoord (Kernel.laneInsert i (zero, rest)) i t))
                  (φ (updateCoord (Kernel.laneInsert i (zero, rest)) i t) i)) =
                fun t => mul (p1 t) (φ1 t) :=
              funext fun t => by
                rw [updateCoord_laneInsert i zero t rest]
            rwa [eqF] at hd
          exact hasRealIntegral_volume_derivative_zero hDiff hCont
            (MeasurableMap.comp FMeas laneSliceMeas) sliceFin hDecay
  have summed := hasRealIntegral_finSum coordVolZero
  rw [finSum_zero] at summed
  have volStein : HasRealIntegral (volumePi d) (fun x => mul (pTilde x) (steinOp score φ dφ x)) zero :=
    summed.congr fun x => by
      rw [finSum_smul, steinOp_eq_finSum]
  have opMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel (steinOp score φ dφ) := by
    have eqOp : steinOp score φ dφ = fun x => finSum (fun i => add (mul (score x i) (φ x i)) (dφ x i)) :=
      funext (steinOp_eq_finSum score φ dφ)
    rw [eqOp]
    exact fun {set} hset => measurable_finSum coordOpMeas hset
  exact hasRealIntegral_withDensity_ofReal_of_mul (fun x => le_of_lt (pPos x)) pMeas opMeas volStein

/-- Multivariate normalized boundary-decay Stein identity: for
`p = normalize (p̃ · λ_d)`, `E_{X ~ p}[⟨s_p(X), φ(X)⟩ + div φ(X)] = 0`,
depending only on the unnormalized score `s_p = ∇ log p̃`. -/
@[trust_claim] theorem stein_identity_normalized {d : Nat}
    {pTilde : (Fin d → Carrier) → Carrier}
    {score φ dφ : (Fin d → Carrier) → (Fin d → Carrier)}
    (pPos : ∀ x, lt zero (pTilde x))
    (pMeas : MeasurableMap (Space.pi fun _ : Fin d => borel) borel pTilde)
    (norm : Measure.IsNormalizable ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x))))
    (logDiff : ∀ x i, HasPartialDerivative (fun y => logIntegral (pTilde y)) x i (score x i))
    (φDiff : ∀ x i, HasPartialDerivative (fun y => φ y i) x i (dφ x i))
    (coordOpMeas : ∀ i, MeasurableMap (Space.pi fun _ : Fin d => borel) borel
      (fun x => add (mul (score x i) (φ x i)) (dφ x i)))
    (coordDerivCont : ∀ x i, Approaches
      (fun h => mul (pTilde (updateCoord x i (add (x i) h)))
        (add (mul (score (updateCoord x i (add (x i) h)) i) (φ (updateCoord x i (add (x i) h)) i))
          (dφ (updateCoord x i (add (x i) h)) i)))
      (mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i))))
    (coordSizeFinite : ∀ i, ENNReal.Finite (lintegral (volumePi d) (fun x =>
      ENNReal.ofReal (abs (mul (pTilde x) (add (mul (score x i) (φ x i)) (dφ x i)))))))
    (coordDecay : ∀ x i, VanishesAtInfinity (fun t => mul (pTilde (updateCoord x i t)) (φ (updateCoord x i t) i))) :
    HasRealIntegral (Measure.normalize ((volumePi d).withDensity (fun x => ENNReal.ofReal (pTilde x))) norm)
      (steinOp score φ dφ) zero :=
  hasRealIntegral_normalize_zero norm
    (stein_identity pPos pMeas logDiff φDiff coordOpMeas coordDerivCont coordSizeFinite coordDecay)

end

end Probability.Inference.Stein
