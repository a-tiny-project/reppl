module

public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import RePPL.Inference.ADEV.Stein.Estimator
public import RePPL.Inference.ADEV.Stein.Score
import RePPL.Ch.Surface
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis
open Probability.Analysis.Gaussian
open Probability.Analysis.Logarithm
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Derivative.Continuous
open Probability.Inference.Stein
open RePPL.Ch
open RePPL.Ch.Syntax
open RePPL.Ch.Syntax.Binding
open RePPL.Ch.Syntax.Core
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base
open RePPL.Ch.Carrier.Scalar
open RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Distributions
open RePPL.Distributions.Normal
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Reverse
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Request
open RePPL.Inference.ADEV.Reverse.Staged
open RePPL.Inference.Exact.Forms.MonteCarlo

/-- Both endpoints of a real-to-real linear residual node require no tape read. -/
abbrev realEnds {context : Ctx}
    {sourcePoint targetPoint : Env base context → Ty.denote (.real .all) base} :
    PointReads sourcePoint ×' PointReads targetPoint :=
  ⟨.inl (.real .all), .inl (.real .all)⟩

/-- Construct an `ADEV/Reverse` `StagedExhibit` for any pure 1D real value
`logVal : Val [ℝ] ℝ` given a pure derivative value `derivVal : Val [ℝ] ℝ`. -/
@[trust_claim] def stagedExhibitOfPure1D
    (logVal derivVal : Val [.real .all] (.real .all))
    (derivPure : Pure derivVal) : StagedExhibit (.real .all) where
  tape := .unit
  tapeType := .unit
  primal := Code.ret (.pair logVal .unit)
  residual := .compose (.transport (.real .all))
    (.scale ⟨derivVal.weaken (.product (.real .all) .unit),
      (Phrase.admitted_rename _ _).trans derivPure⟩)
  reads := ⟨realEnds, realEnds, realEnds⟩

/-- Construct a certified `ADEV/Reverse` `StagedAnswer` for `Code.ret logVal`
from any pure 1D log-density `logVal` and pure derivative `derivVal` satisfying
`HasDerivative (fun t => logVal(t)) x (derivVal(x))` everywhere. -/
@[trust_claim] noncomputable def stagedAnswerOfPure1D
    {logVal derivVal : Val [.real .all] (.real .all)}
    (logPure : Pure logVal) (derivPure : Pure derivVal)
    (hasDeriv : ∀ x : Carrier,
      HasDerivative (fun t => (logVal.eval base logPure (⟨t, trivial⟩, ())).val) x
        (derivVal.eval base derivPure (⟨x, trivial⟩, ())).val) :
    StagedAnswer Euclidean.real (fun _ => True) (Code.ret logVal) := by
  let exhibit := stagedExhibitOfPure1D logVal derivVal derivPure
  let logInterp : FirstOrderInterpretation Euclidean.real.parameter_context (.real .all) (Code.ret logVal) :=
    FirstOrderInterpretation.ret logPure
  have primalPure : Pure (Phrase.pair logVal .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, logPure]
  let primalInterp : FirstOrderInterpretation Euclidean.real.parameter_context
      (Syntax.FirstOrder.product (.real .all) .unit) exhibit.primal :=
    FirstOrderInterpretation.ret primalPure
  let jet : DirectionalJet (ty := .real .all) (fun _ => True) :=
    { value := fun point => (logVal.eval base logPure (point.val, ())).val
      derivative := fun point direction =>
        mul (derivVal.eval base derivPure (point.val, ())).val direction.val }
  have jetLaw : (directionalRequest Euclidean.real (fun _ => True)
      (Exact.Requests.semanticValue (DirectionalJet fun _ => True))).Sat
      (logInterp.kernel.precomp (encodeParameter (ty := .real .all) (fun _ => True))
        (encodeParameter_measurable Euclidean.real (fun _ => True))) jet :=
    ⟨fun parameter => (logVal.eval base logPure (parameter, ())).val,
      fun point => by
        rw [Kernel.precomp_apply]
        erw [FirstOrderInterpretation.kernel_ret_eval logPure logInterp (point.val, ())]
        exact hasRealIntegral_dirac _ _ (real_inclusion_measurable .all),
      fun point =>
        ⟨rfl, fun _ => ⟨one, one_positive, fun _ _ => trivial⟩, fun direction => by
          have dLine : HasDerivative (fun step => add point.val.val (mul step direction.val)) zero direction.val := by
            have h := hasDerivative_add (hasDerivative_const point.val.val zero)
              (hasDerivative_mul (hasDerivative_identity zero) (hasDerivative_const direction.val zero))
            have eqV : add zero (add (mul one direction.val) (mul zero zero)) = direction.val := by real_grind
            rwa [eqV] at h
          have dComp := hasDerivative_comp
            (outer := fun t => (logVal.eval base logPure (⟨t, trivial⟩, ())).val)
            (inner := fun step => add point.val.val (mul step direction.val))
            (by
              have h0 : add point.val.val (mul zero direction.val) = point.val.val := by real_grind
              rw [h0]
              exact hasDeriv point.val.val)
            dLine
          have ptEq : (⟨point.val.val, trivial⟩ : base.Refined .all) = point.val := Subtype.ext rfl
          rw [ptEq] at dComp
          have eqLine : (fun step => (logVal.eval base logPure (Euclidean.real.line point.val direction step, ())).val) =
              fun value => (logVal.eval base logPure (⟨add point.val.val (mul value direction.val), trivial⟩, ())).val :=
            funext fun step => by
              have hLine : Euclidean.real.line point.val direction step =
                  ⟨add point.val.val (mul step direction.val), trivial⟩ := by
                apply Subtype.ext
                have hf := congrFun (Euclidean.real.flatten_line point.val direction step) ⟨0, by decide⟩
                exact hf
              rw [hLine]
          unfold HasDirectionalDerivative
          rw [eqLine]
          exact dComp⟩⟩
  have estimates : stagedEstimates Euclidean.real jet (exhibit.family primalInterp) :=
    StagedExhibit.stagedEstimates_family exhibit primalInterp fun point direction => by
      erw [FirstOrderInterpretation.kernel_ret_eval primalPure primalInterp (point.val, ())]
      have hWeaken : ∀ s, (derivVal.weaken (.product (.real .all) .unit)).eval base
            ((Phrase.admitted_rename _ _).trans derivPure) (s, point.val, ()) =
          derivVal.eval base derivPure (point.val, ()) := fun s => by
        simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
      simp only [exhibit, stagedExhibitOfPure1D, Lin.denote, TapeRead.at, hWeaken, phrase_eval]
      exact ⟨hasRealIntegral_dirac _ _ (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _)),
        hasRealIntegral_dirac _ _ (MeasurableMap.constant _ borel _)⟩
  exact stagedAnswer Euclidean.real (fun _ => True) logInterp jetLaw exhibit primalInterp estimates

/-- Unnormalized standard-normal log-density `log p̃_c(x) = c - (1/2) x²` with
arbitrary additive log-normalizer `c : Rat` (representing scale factor `exp c`). -/
@[trust_claim] def stdNormalUnnormLogVal (c : Rat) : Val [.real .all] (.real .all) :=
  ch% x ⊢ (c : ℝ) - (1/2 : ℝ) * x^2

@[trust_claim] theorem stdNormalUnnormLogVal_pure (c : Rat) : Pure (stdNormalUnnormLogVal c) := by
  change Phrase.admitted _ = true
  simp [stdNormalUnnormLogVal, Phrase.admitted, Ty.total]

/-- Pure λCh derivative `-x` of `stdNormalUnnormLogVal c` (cancelling `c`). -/
@[trust_claim] def negIdVal : Val [.real .all] (.real .all) := ch% x ⊢ -x

@[trust_claim] theorem negIdVal_pure : Pure negIdVal := by
  change Phrase.admitted _ = true
  simp [negIdVal, Phrase.admitted, Ty.total]

/-- Exact derivative of `stdNormalUnnormLogVal c` is `-x` for every `c : Rat`. -/
@[trust_claim] theorem stdNormalUnnormLogVal_hasDerivative (c : Rat) (x : Carrier) :
    HasDerivative
      (fun t => ((stdNormalUnnormLogVal c).eval base (stdNormalUnnormLogVal_pure c) (⟨t, trivial⟩, ())).val)
      x ((negIdVal.eval base negIdVal_pure (⟨x, trivial⟩, ())).val) := by
  have eqLog : (fun t : Carrier => ((stdNormalUnnormLogVal c).eval base (stdNormalUnnormLogVal_pure c) (⟨t, trivial⟩, ())).val) =
      fun t => sub (selection.ofRat c) (mul (selection.ofRat (1 / 2)) (mul t t)) :=
    funext fun t => by
      simp only [stdNormalUnnormLogVal, phrase_eval, BinaryOp.eval, LiteralForm.denote, Var.get]; rfl
  have eqNeg : (negIdVal.eval base negIdVal_pure (⟨x, trivial⟩, ())).val = neg x := by
    simp only [negIdVal, phrase_eval, UnaryOp.eval, Var.get]; rfl
  rw [eqLog, eqNeg]
  have dSq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
  have dHalf := hasDerivative_smul (selection.ofRat (1 / 2)) dSq
  have dSub := hasDerivative_sub (hasDerivative_const (selection.ofRat c) x) dHalf
  have h2Half : mul (selection.ofRat (1 / 2)) (add one one) = one := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    rw [← h2, ← ofRat_mul, ← ofRat_one]
    exact congrArg selection.ofRat (by decide +kernel)
  have alg : sub zero (mul (selection.ofRat (1 / 2)) (add (mul one x) (mul x one))) = neg x := by
    real_grind
  rwa [alg] at dSub

/-- Certified `ADEV/Reverse` `StagedAnswer` for the unnormalized standard-normal
log-density `c - (1/2) x²`. -/
@[trust_claim] noncomputable def stdNormalUnnormStagedAnswer (c : Rat) :
    StagedAnswer Euclidean.real (fun _ => True) (Code.ret (stdNormalUnnormLogVal c)) :=
  stagedAnswerOfPure1D (stdNormalUnnormLogVal_pure c) negIdVal_pure
    (stdNormalUnnormLogVal_hasDerivative c)

/-- Pure λCh score `Val [ℝ] ℝ` automatically extracted from
`stdNormalUnnormStagedAnswer c` via `ADEV/Reverse` (`scoreValOfStaged`). -/
@[trust_claim] noncomputable def stdNormalScoreVal (c : Rat) : Val [.real .all] (.real .all) :=
  scoreValOfStaged (stdNormalUnnormStagedAnswer c).exhibit (ch% (stdNormalUnnormLogVal c, ()))

@[trust_claim] theorem stdNormalScoreVal_pure (c : Rat) : Pure (stdNormalScoreVal c) := by
  have primalPure : Pure (Phrase.pair (stdNormalUnnormLogVal c) .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, stdNormalUnnormLogVal_pure c]
  exact scoreValOfStaged_pure (stdNormalUnnormStagedAnswer c).exhibit primalPure

/-- Evaluating the `ADEV/Reverse`-extracted score `stdNormalScoreVal c` gives
`-x` identically, completely cancelling any additive log-normalizer `c`. -/
@[trust_claim] theorem stdNormalScoreVal_eval_eq_neg (c : Rat) (x : base.Refined .all) :
    ((stdNormalScoreVal c).eval base (stdNormalScoreVal_pure c) (x, ())).val = neg x.val := by
  have primalPure : Pure (Phrase.pair (stdNormalUnnormLogVal c) .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, stdNormalUnnormLogVal_pure c]
  have hEval := scoreValOfStaged_eval (stdNormalUnnormStagedAnswer c).exhibit primalPure x
  have hVal := congrArg Subtype.val hEval
  refine hVal.trans ?_
  have hWeaken : (negIdVal.weaken (.product (.real .all) .unit)).eval base
        ((Phrase.admitted_rename _ _).trans negIdVal_pure)
        ((Phrase.pair (stdNormalUnnormLogVal c) .unit).eval base primalPure (x, ()), x, ()) =
      negIdVal.eval base negIdVal_pure (x, ()) := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  simp only [stdNormalUnnormStagedAnswer, stagedAnswerOfPure1D, stagedAnswer,
    stagedExhibitOfPure1D, Lin.transpose, Lin.denote, TapeRead.at, hWeaken,
    Fiber.encode, Linear.Fiber.ofReal, Lane.encode, Fiber.scale, Fiber.transport, Lane.ofReal]
  simp only [negIdVal, phrase_eval, UnaryOp.eval, Var.get]
  exact mul_one (neg x.val)

/-- The `ADEV/Reverse`-extracted score `stdNormalScoreVal c` is an exact
`Stein.HasPartialDerivative` of `log (exp(c) * exp(-x²/2))`, independent of `c`. -/
@[trust_claim] theorem stdNormalScoreVal_hasPartialDerivative (c : Rat)
    (z : FiniteVector.carrier 1) (i : Fin 1) :
    HasPartialDerivative
      (fun w => logIntegral (mul (exp (selection.ofRat c)) (exp (neg (half (mul (w 0) (w 0)))))))
      z i (scoreCoordsOfVal Euclidean.real (stdNormalScoreVal_pure c) z i) := by
  have primalPure : Pure (Phrase.pair (stdNormalUnnormLogVal c) .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, stdNormalUnnormLogVal_pure c]
  have hDiff := scoreValOfStaged_hasPartialDerivative Euclidean.real
    (stdNormalUnnormLogVal_pure c) (stdNormalUnnormStagedAnswer c) primalPure rfl
    (fun pt => by simp only [phrase_eval])
  refine scoreCoords_hasPartialDerivative_of_log_eq Euclidean.real
    (stdNormalUnnormLogVal_pure c) (stdNormalScoreVal_pure c) (fun w => ?_) hDiff z i
  let w0 : Carrier := w ⟨0, by decide⟩
  simp only [stdNormalUnnormLogVal, phrase_eval, BinaryOp.eval, LiteralForm.denote, Var.get]
  change sub (selection.ofRat c) (mul (selection.ofRat (1 / 2)) (mul w0 w0)) =
    logIntegral (mul (exp (selection.ofRat c)) (exp (neg (half (mul w0 w0)))))
  rw [← exp_add, Probability.Analysis.log_exp]
  have hHalf : mul (selection.ofRat (1 / 2)) (mul w0 w0) = half (mul w0 w0) := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have h2Half : mul (selection.ofRat 2) (selection.ofRat (1 / 2)) = one := by
      rw [← ofRat_mul, ← ofRat_one]; exact congrArg selection.ofRat (by decide +kernel)
    have hh := add_half (mul w0 w0)
    rw [h2] at h2Half; real_grind
  rw [hHalf]; real_grind

/-- Closed executable λCh Gaussian sampler `N(μ, var)` (`var > 0`). -/
@[trust_claim] def gaussian1DSamplerProg (μ : Rat) (var : Domain.RatIn .positive) :
    Code [] .prob (.real .all) := ch% Polar.Family.Kernel.gaussian ((μ : ℝ), (var : ℝ>0))

/-- Safe first-order interpretation of `gaussian1DSamplerProg μ var`. -/
@[trust_claim] theorem gaussian1DSamplerInterp (μ : Rat) (var : Domain.RatIn .positive) :
    FirstOrderInterpretation FirstOrderContext.nil (Syntax.FirstOrder.real .all)
      (gaussian1DSamplerProg μ var) := by
  refine ⟨?_⟩
  change Meaning.Safe (Polar.Family.Kernel.gaussian.subst _) _
  apply Meaning.Safe.subst
  · intro _ v
    cases v with
    | head =>
        exact Meaning.Safe.of_pure rfl _
    | tail e => nomatch e
  · exact Polar.Family.Kernel.gaussian_safe

/-- The semantic law of `gaussian1DSamplerProg μ var` is the exact Gaussian
measure `Gaussian.law (ofRat μ) (ofRat var)` lifted to `base.Refined .all`. -/
@[trust_claim] theorem gaussian1DSampler_kernel (μ : Rat) (var : Domain.RatIn .positive) :
    (gaussian1DSamplerInterp μ var).kernel () =
      (Gaussian.law (selection.ofRat μ) (selection.ofRat var.val)).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let arg : Val [] Polar.Proposal.parameterType := .pair (.rat .all ⟨μ, rfl⟩) (.rat .positive var)
  have argPure : Pure arg := rfl
  refine (Polar.Family.Kernel.gaussian_call_kernel argPure (Meaning.Safe.of_pure argPure _)
    (gaussian1DSamplerInterp μ var) ()).trans ?_
  rw [Normal.kernel_apply]
  simp only [arg, Normal.decode, phrase_eval, LiteralForm.denote]
  rfl

/-- Lift any binary real integral over `Gaussian.law μ var ⊗ Gaussian.law μ var`
to `gaussian1DSamplerInterp μ var`. -/
@[trust_claim] theorem hasRealIntegral_gaussian1DSampler_pair (μ : Rat) (var : Domain.RatIn .positive)
    {f : Carrier → Carrier → Carrier} {val : Carrier}
    (fMeas : MeasurableMap (Space.product borel borel) borel (fun xy => f xy.1 xy.2))
    (hf : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) (selection.ofRat var.val))
        (Gaussian.law (selection.ofRat μ) (selection.ofRat var.val))
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability _ _).to_finite))
      (fun xy => f xy.1 xy.2) val) :
    HasRealIntegral
      (Measure.prod ((gaussian1DSamplerInterp μ var).kernel ())
        ((gaussian1DSamplerInterp μ var).kernel ())
        ((gaussian1DSamplerInterp μ var).graded.sfinite.measure ()))
      (fun pair => f pair.1.val pair.2.val) val := by
  let lawG := Gaussian.law (selection.ofRat μ) (selection.ofRat var.val)
  have probG := Gaussian.law_isProbability (selection.ofRat μ) (selection.ofRat var.val)
  let sfG := Measure.SFinite.ofFinite probG.to_finite
  let sfL : Measure.SFinite ((gaussian1DSamplerInterp μ var).kernel ()) :=
    (gaussian1DSamplerInterp μ var).graded.sfinite.measure ()
  let pairMap : Carrier × Carrier → base.Refined .all × base.Refined .all :=
    fun xy => (Carrier.Stock.Real.realLift xy.1, Carrier.Stock.Real.realLift xy.2)
  have pairMeas : MeasurableMap (Space.product borel borel)
      (Space.product (realSpace .all) (realSpace .all)) pairMap :=
    Space.pair_measurable
      (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable (Space.first_measurable _ _))
      (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable (Space.second_measurable _ _))
  have prodEq : Measure.prod ((gaussian1DSamplerInterp μ var).kernel ())
        ((gaussian1DSamplerInterp μ var).kernel ()) sfL =
      (Measure.prod lawG lawG sfG).map pairMap pairMeas := by
    refine Measure.ext fun set hset => ?_
    rw [Measure.map_apply _ pairMap pairMeas hset,
      Measure.prod_apply ((gaussian1DSamplerInterp μ var).kernel ())
        ((gaussian1DSamplerInterp μ var).kernel ()) sfL hset,
      Measure.prod_apply lawG lawG sfG (pairMeas hset)]
    have hK := gaussian1DSampler_kernel μ var
    have sliceMeas : ENNRealMeasurable (realSpace .all)
        (fun input => (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
          (Set.preimage (fun value => (input, value)) set)) := by
      have indMeas : ENNRealMeasurable (Space.product (realSpace .all) (realSpace .all))
          (fun xy => ennrealIndicator set (fun _ => ENNReal.one) (xy.1, xy.2)) :=
        ENNRealMeasurable.indicator hset (ENNRealMeasurable.constant _ ENNReal.one)
      have hJ := Kernel.lintegral_measurable_joint
        (Kernel.const (realSpace .all) (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable))
        (Kernel.IsSFinite.const (realSpace .all)
          (Measure.SFinite.ofFinite (probG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable).to_finite))
        (function := fun x y => ennrealIndicator set (fun _ => ENNReal.one) (x, y)) indMeas
      change ENNRealMeasurable (realSpace .all)
        (fun input => lintegral (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
          (fun y => ennrealIndicator set (fun _ => ENNReal.one) (input, y))) at hJ
      have eqF : (fun input : base.Refined .all =>
            lintegral (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
              (fun y => ennrealIndicator set (fun _ => ENNReal.one) (input, y))) =
          fun input => (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
            (Set.preimage (fun value => (input, value)) set) := funext fun input => by
        have sliceSet : (realSpace .all).Measurable (Set.preimage (fun value => (input, value)) set) :=
          (Space.pair_measurable (MeasurableMap.constant _ _ input) (MeasurableMap.identity _)) hset
        change lintegral (lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
            (ennrealIndicator (Set.preimage (fun value => (input, value)) set) (fun _ => ENNReal.one)) = _
        erw [lintegral_indicator _ _ sliceSet, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]; rfl
      rwa [eqF] at hJ
    change (gaussian1DSamplerInterp μ var).kernel () =
      lawG.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable at hK
    rw [hK]
    erw [lintegral_map lawG Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable sliceMeas]
    congr 1; funext x
    have sliceSet : (realSpace .all).Measurable
        (Set.preimage (fun value => (Carrier.Stock.Real.realLift x, value)) set) :=
      (Space.pair_measurable (MeasurableMap.constant _ _ (Carrier.Stock.Real.realLift x))
        (MeasurableMap.identity _)) hset
    exact Measure.map_apply lawG Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable sliceSet
  rw [prodEq]
  have fMeasLift : MeasurableMap (Space.product (realSpace .all) (realSpace .all)) borel
      (fun pair => f pair.1.val pair.2.val) :=
    MeasurableMap.comp fMeas
      (Space.pair_measurable
        (MeasurableMap.comp (real_inclusion_measurable .all) (Space.first_measurable _ _))
        (MeasurableMap.comp (real_inclusion_measurable .all) (Space.second_measurable _ _)))
  exact hasRealIntegral_map (Measure.prod lawG lawG sfG) pairMap pairMeas fMeasLift hf

/-- Certified `Unbiased` λCh 1D RBF KSD² U-statistic estimator whose score is
extracted automatically from an unnormalized standard-normal log-density
`c - (1/2) x²` via `ADEV/Reverse` (`stdNormalScoreVal c`), evaluated over
`count ≥ 2` i.i.d. draws from `gaussian1DSamplerProg μ 1`. -/
@[trust_claim] theorem stdNormal_rbfKsd1D_unbiased (c : Rat) (count : Nat) (hCount : 2 ≤ count)
    (invVar : Domain.RatIn .positive) (μ : Rat) {ksdVal : Carrier}
    (ksdMeas : MeasurableMap (Space.product borel borel) borel
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2)))
    (ksdInt : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) one) (Gaussian.law (selection.ofRat μ) one)
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability (selection.ofRat μ) one).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal) :
    Unbiased (drawsFirstOrder count (gaussian1DSamplerInterp μ ⟨1, by decide⟩)).kernel
      (fun input table =>
        ((uStatisticVal count (rbfSteinKernel1DVal invVar (stdNormalScoreVal c))).eval base
          (uStatisticVal_pure count FirstOrderContext.nil (Syntax.FirstOrder.real .all)
            (rbfSteinKernel1DVal_pure invVar (stdNormalScoreVal_pure c)))
          (table, input)).val)
      (fun _ => ksdVal) := by
  have scoreEq : (fun z : Fin 1 → Carrier => fun _ : Fin 1 =>
        ((stdNormalScoreVal c).eval base (stdNormalScoreVal_pure c) (⟨z 0, trivial⟩, ())).val) =
      fun z _ => neg (z 0) :=
    funext fun z => funext fun _ => stdNormalScoreVal_eval_eq_neg c ⟨z 0, trivial⟩
  refine rbfKsd1D_unbiased count hCount invVar (stdNormalScoreVal_pure c)
    (gaussian1DSamplerInterp μ ⟨1, by decide⟩) ?_
  rw [scoreEq]
  have h1 : selection.ofRat (1 : Rat) = one := ofRat_one
  have ksdInt1 : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability _ _).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal := by
    rwa [h1]
  exact hasRealIntegral_gaussian1DSampler_pair μ ⟨1, by decide⟩
    (f := fun x y => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
      (vec1 x) (vec1 y)) ksdMeas ksdInt1

/-- Parameter substitution supplying `σ = 1` and `μ = 0` to `Prelude.Normal.normal`. -/
@[trust_claim] def stdNormalSubst : Substitution [.real .positive, .real .all] [] :=
  (Assignment.cons (.rat .positive ⟨1, by decide⟩)
    (Assignment.cons (.rat .all ⟨0, rfl⟩) Assignment.nil)).substitution

/-- Closed unnormalized probabilistic program `M` sampling from `N(0, 1)` and
scoring by an arbitrary unnormalized log-weight `logZ : Rat` (normalizing
constant `Z = exp logZ`, never computed by the Stein diagnostic). -/
@[trust_claim] def unnormalizedStdNormalProg (logZ : Rat) : Code [] .sfin (.real .all) :=
  ch% do
    let x ← RePPL.Distributions.Prelude.Normal.normal 0 1
    score ((exp (logZ : ℝ) : ℝ>0) : ℝ≥0)
    return x

/-- Compositional `PositiveLogDensity` answer (`RePPL.Inference.Density.Log`)
derived automatically for `unnormalizedStdNormalProg logZ` against Lebesgue
measure on `ℝ` via `conditionExpPosAt` + `normalSubstPositiveLogDensityAt`,
producing a pure `RealScalar [.real .all]` with zero `log(exp(...))` round-trip. -/
@[trust_claim] noncomputable def unnormalizedStdNormalPositiveLog (logZ : Rat) :
    RePPL.Inference.Core.Law.LawAnswer
      (RePPL.Inference.Density.Log.positiveLogDensityAt
        (Probability.QuasiBorel.Hom.identity (Ch.Meaning.Space.Types.environment []))
        (.real .all) (fun _ => RePPL.Inference.Density.Law.lebesgueLaw))
      (unnormalizedStdNormalProg logZ) :=
  RePPL.Inference.Density.Log.Rules.conditionExpPosAt rfl
    (RePPL.Inference.Density.Log.Distributions.normalSubstPositiveLogDensityAt
      (sub := stdNormalSubst) rfl rfl)

/-- Evaluating the `PositiveLogDensity` exhibit of `unnormalizedStdNormalProg logZ`
equals `logZ + Normal.LogDensity.logDensity x 0 1`. -/
@[trust_claim] theorem unnormalizedStdNormalPositiveLog_eval (logZ : Rat) (x : base.Refined .all) :
    ((unnormalizedStdNormalPositiveLog logZ).exhibit.value.eval base
        (unnormalizedStdNormalPositiveLog logZ).exhibit.executable (x, ())).val =
      add (selection.ofRat logZ) (RePPL.Distributions.Normal.LogDensity.logDensity x.val zero one) := by
  have hSubAgrees : Substitution.Agrees base
      (Substitution.lift stdNormalSubst :
        Substitution [.real .all, .real .positive, .real .all] [.real .all])
      (x, ⟨selection.ofRat 1, by rw [ofRat_one]; exact one_positive⟩,
        ⟨selection.ofRat 0, trivial⟩, ()) (x, ()) := by
    intro _ v _
    cases v with
    | head =>
        change ((Val.var .head : Val [.real .all] (.real .all)).eval base _ (x, ())) = x
        simp [phrase_eval, Var.get]
    | tail w =>
        cases w with
        | head =>
            change ((Val.rat .positive ⟨1, by decide⟩ : Val [.real .all] (.real .positive)).eval base _ (x, ())) = _
            simp [phrase_eval, LiteralForm.denote, Var.get]; rfl
        | tail w2 =>
            cases w2 with
            | head =>
                change ((Val.rat .all ⟨0, rfl⟩ : Val [.real .all] (.real .all)).eval base _ (x, ())) = _
                simp [phrase_eval, LiteralForm.denote, Var.get]; rfl
            | tail e => exact nomatch e
  have hSubPure : ∀ {t : Ty} (v : Var [.real .positive, .real .all] t), Pure (stdNormalSubst v)
    | _, .head => rfl
    | _, .tail .head => rfl
    | _, .tail (.tail e) => nomatch e
  have hNormPure : Pure RePPL.Inference.Density.Log.Distributions.normalLogDensityVal := rfl
  have hSubstPure : Pure (RePPL.Inference.Density.Log.Distributions.normalLogDensityVal.subst
      (Substitution.lift stdNormalSubst)) :=
    Phrase.admitted_subst _ (RePPL.Inference.Density.Combinators.substLift_admitted hSubPure) hNormPure
  have hSubstEval := Phrase.eval_subst base
    RePPL.Inference.Density.Log.Distributions.normalLogDensityVal
    (Substitution.lift stdNormalSubst) _ (x, ()) hSubAgrees hNormPure hSubstPure
  have hNormEval := RePPL.Inference.Density.Log.Distributions.normalLogDensityVal_eval x
    ⟨selection.ofRat 1, by rw [ofRat_one]; exact one_positive⟩ ⟨selection.ofRat 0, trivial⟩
  have hExhEq : (unnormalizedStdNormalPositiveLog logZ).exhibit.value =
      .binary (.add rfl) (.rat .all ⟨logZ, rfl⟩)
        (RePPL.Inference.Density.Log.Distributions.normalLogDensityVal.subst
          (Substitution.lift stdNormalSubst)) := rfl
  have hEvalSplit : ((unnormalizedStdNormalPositiveLog logZ).exhibit.value.eval base
        (unnormalizedStdNormalPositiveLog logZ).exhibit.executable (x, ())).val =
      add (selection.ofRat logZ)
        ((RePPL.Inference.Density.Log.Distributions.normalLogDensityVal.subst
          (Substitution.lift stdNormalSubst)).eval base hSubstPure (x, ())).val := by
    have hBinPure : Pure (.binary (.add rfl) (.rat .all ⟨logZ, rfl⟩)
        (RePPL.Inference.Density.Log.Distributions.normalLogDensityVal.subst
          (Substitution.lift stdNormalSubst)) : Val [.real .all] (.real .all)) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, hSubstPure]
    have hCongr : ((unnormalizedStdNormalPositiveLog logZ).exhibit.value.eval base
          (unnormalizedStdNormalPositiveLog logZ).exhibit.executable (x, ())) =
        ((Phrase.binary (.add rfl) (.rat .all ⟨logZ, rfl⟩)
          (RePPL.Inference.Density.Log.Distributions.normalLogDensityVal.subst
            (Substitution.lift stdNormalSubst))).eval base hBinPure (x, ())) := by
      exact RePPL.Distributions.Normal.LogDensity.eval_congr hExhEq _ hBinPure (x, ())
    rw [congrArg Subtype.val hCongr]
    simp only [phrase_eval, BinaryOp.eval, LiteralForm.denote]
    rfl
  rw [hEvalSplit, congrArg Subtype.val hSubstEval, hNormEval]
  dsimp only
  rw [ofRat_zero, ofRat_one, mul_one]

/-- Exact derivative of the `PositiveLogDensity` exhibit of
`unnormalizedStdNormalProg logZ` is `-x`, independent of `logZ` and `-log(2π)/2`. -/
@[trust_claim] theorem unnormalizedStdNormalPositiveLog_hasDerivative (logZ : Rat) (x : Carrier) :
    HasDerivative
      (fun t => ((unnormalizedStdNormalPositiveLog logZ).exhibit.value.eval base
        (unnormalizedStdNormalPositiveLog logZ).exhibit.executable (⟨t, trivial⟩, ())).val)
      x ((negIdVal.eval base negIdVal_pure (⟨x, trivial⟩, ())).val) := by
  have eqLog : (fun t : Carrier => ((unnormalizedStdNormalPositiveLog logZ).exhibit.value.eval base
        (unnormalizedStdNormalPositiveLog logZ).exhibit.executable (⟨t, trivial⟩, ())).val) =
      fun t => add (selection.ofRat logZ)
        (sub (neg (div (mul (sub t zero) (sub t zero)) (mul (selection.ofRat 2) one)))
          (div (logIntegral (mul (mul (selection.ofRat 2) pi) one)) (selection.ofRat 2))) :=
    funext fun t => unnormalizedStdNormalPositiveLog_eval logZ ⟨t, trivial⟩
  have eqNeg : (negIdVal.eval base negIdVal_pure (⟨x, trivial⟩, ())).val = neg x := by
    simp only [negIdVal, phrase_eval, UnaryOp.eval, Var.get]; rfl
  rw [eqLog, eqNeg]
  have h2Pos : lt zero (selection.ofRat 2) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 2).mpr (by decide)
  have h2Eq : selection.ofRat 2 = add one one := by
    rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
  have h2Inv : mul (selection.ofRat 2) (inverse (selection.ofRat 2)) = one :=
    mul_inverse_cancel_of_positive h2Pos
  have eqSimp : (fun t : Carrier => add (selection.ofRat logZ)
        (sub (neg (div (mul (sub t zero) (sub t zero)) (mul (selection.ofRat 2) one)))
          (div (logIntegral (mul (mul (selection.ofRat 2) pi) one)) (selection.ofRat 2)))) =
      fun t => sub (sub (selection.ofRat logZ)
          (div (logIntegral (mul (mul (selection.ofRat 2) pi) one)) (selection.ofRat 2)))
        (mul (inverse (selection.ofRat 2)) (mul t t)) := funext fun t => by
    rw [div_eq_mul_inverse, mul_one]; real_grind
  rw [eqSimp]
  have dSq := hasDerivative_mul (hasDerivative_identity x) (hasDerivative_identity x)
  have dScaled := hasDerivative_smul (inverse (selection.ofRat 2)) dSq
  have dSub := hasDerivative_sub
    (hasDerivative_const (sub (selection.ofRat logZ)
      (div (logIntegral (mul (mul (selection.ofRat 2) pi) one)) (selection.ofRat 2))) x)
    dScaled
  have alg : sub zero (mul (inverse (selection.ofRat 2)) (add (mul one x) (mul x one))) = neg x := by
    real_grind
  rwa [alg] at dSub

/-- Certified `ADEV/Reverse` `StagedAnswer` differentiating the
`PositiveLogDensity` exhibit of `unnormalizedStdNormalProg logZ`. -/
@[trust_claim] noncomputable def unnormalizedStdNormalStagedAnswer (logZ : Rat) :
    StagedAnswer Euclidean.real (fun _ => True)
      (Code.ret (unnormalizedStdNormalPositiveLog logZ).exhibit.value) :=
  stagedAnswerOfPure1D (unnormalizedStdNormalPositiveLog logZ).exhibit.executable negIdVal_pure
    (unnormalizedStdNormalPositiveLog_hasDerivative logZ)

/-- Pure λCh score `Val [ℝ] ℝ` extracted automatically from
`unnormalizedStdNormalProg logZ` via `PositiveLogDensity` (`Density.Log`) +
`ADEV/Reverse` (`scoreValOfStaged`). -/
@[trust_claim] noncomputable def unnormalizedStdNormalScoreVal (logZ : Rat) :
    Val [.real .all] (.real .all) :=
  let logDensity := (unnormalizedStdNormalPositiveLog logZ).exhibit.value
  scoreValOfStaged (unnormalizedStdNormalStagedAnswer logZ).exhibit (ch% (logDensity, ()))

@[trust_claim] theorem unnormalizedStdNormalScoreVal_pure (logZ : Rat) :
    Pure (unnormalizedStdNormalScoreVal logZ) := by
  have primalPure : Pure (Phrase.pair (unnormalizedStdNormalPositiveLog logZ).exhibit.value .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, (unnormalizedStdNormalPositiveLog logZ).exhibit.executable]
  exact scoreValOfStaged_pure (unnormalizedStdNormalStagedAnswer logZ).exhibit primalPure

/-- Evaluating the `PositiveLogDensity` + `ADEV/Reverse` extracted score
`unnormalizedStdNormalScoreVal logZ` yields `-x` identically, cancelling `logZ`
and `-log(2π)/2`. -/
@[trust_claim] theorem unnormalizedStdNormalScoreVal_eval_eq_neg (logZ : Rat)
    (x : base.Refined .all) :
    ((unnormalizedStdNormalScoreVal logZ).eval base
      (unnormalizedStdNormalScoreVal_pure logZ) (x, ())).val = neg x.val := by
  have primalPure : Pure (Phrase.pair (unnormalizedStdNormalPositiveLog logZ).exhibit.value .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, (unnormalizedStdNormalPositiveLog logZ).exhibit.executable]
  have hEval := scoreValOfStaged_eval (unnormalizedStdNormalStagedAnswer logZ).exhibit primalPure x
  have hVal := congrArg Subtype.val hEval
  refine hVal.trans ?_
  have hWeaken : (negIdVal.weaken (.product (.real .all) .unit)).eval base
        ((Phrase.admitted_rename _ _).trans negIdVal_pure)
        ((Phrase.pair (unnormalizedStdNormalPositiveLog logZ).exhibit.value .unit).eval base
          primalPure (x, ()), x, ()) =
      negIdVal.eval base negIdVal_pure (x, ()) := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  simp only [unnormalizedStdNormalStagedAnswer, stagedAnswerOfPure1D, stagedAnswer,
    stagedExhibitOfPure1D, Lin.transpose, Lin.denote, TapeRead.at, hWeaken,
    Fiber.encode, Linear.Fiber.ofReal, Lane.encode, Fiber.scale, Fiber.transport, Lane.ofReal]
  simp only [negIdVal, phrase_eval, UnaryOp.eval, Var.get]
  exact mul_one (neg x.val)

/-- End-to-end `PositiveLogDensity` + `ADEV/Reverse` score derivative certification
for `unnormalizedStdNormalProg logZ`: `unnormalizedStdNormalScoreVal logZ` is an
exact `Stein.HasPartialDerivative` of the semantic unnormalized log-density
witness (with strict positivity everywhere). -/
@[trust_claim] theorem unnormalizedStdNormalScoreVal_hasPartialDerivative (logZ : Rat)
    (z : FiniteVector.carrier 1) (i : Fin 1) :
    HasPartialDerivative
      (fun w => logIntegral (Probability.QuasiBorel.Hom.apply
        (unnormalizedStdNormalPositiveLog logZ).witness
        (Ch.Meaning.Space.Comparison.ofAtomic Euclidean.real.firstOrder
          (Euclidean.real.unflatten w), ())).toReal)
      z i (scoreCoordsOfVal Euclidean.real (unnormalizedStdNormalScoreVal_pure logZ) z i) := by
  have primalPure : Pure (Phrase.pair (unnormalizedStdNormalPositiveLog logZ).exhibit.value .unit) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, (unnormalizedStdNormalPositiveLog logZ).exhibit.executable]
  exact scoreValOfStaged_hasPartialDerivative_of_positiveLogDensity Euclidean.real
    (unnormalizedStdNormalPositiveLog logZ) (unnormalizedStdNormalStagedAnswer logZ)
    primalPure rfl (fun _ => by simp only [phrase_eval]) () z i

/-- The semantic unnormalized density witness of `unnormalizedStdNormalProg logZ`
is strictly positive everywhere. -/
@[trust_claim] theorem unnormalizedStdNormalPositiveLog_witness_ne_zero (logZ : Rat)
    (w : FiniteVector.carrier 1) :
    Probability.QuasiBorel.Hom.apply (unnormalizedStdNormalPositiveLog logZ).witness
      (Ch.Meaning.Space.Comparison.ofAtomic Euclidean.real.firstOrder
        (Euclidean.real.unflatten w), ()) ≠ ENNReal.zero :=
  RePPL.Inference.Density.Log.pos_witness_ne_zero (unnormalizedStdNormalPositiveLog logZ) () _

/-- Certified `Unbiased` λCh 1D RBF KSD² U-statistic estimator whose score is
extracted automatically from `unnormalizedStdNormalProg logZ` via
`PositiveLogDensity` (`RePPL.Inference.Density.Log`) + `ADEV/Reverse`. -/
@[trust_claim] theorem unnormalizedStdNormal_rbfKsd1D_unbiased (logZ : Rat) (count : Nat)
    (hCount : 2 ≤ count) (invVar : Domain.RatIn .positive) (μ : Rat) {ksdVal : Carrier}
    (ksdMeas : MeasurableMap (Space.product borel borel) borel
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2)))
    (ksdInt : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) one) (Gaussian.law (selection.ofRat μ) one)
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability (selection.ofRat μ) one).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal) :
    Unbiased (drawsFirstOrder count (gaussian1DSamplerInterp μ ⟨1, by decide⟩)).kernel
      (fun input table =>
        ((uStatisticVal count (rbfSteinKernel1DVal invVar (unnormalizedStdNormalScoreVal logZ))).eval base
          (uStatisticVal_pure count FirstOrderContext.nil (Syntax.FirstOrder.real .all)
            (rbfSteinKernel1DVal_pure invVar (unnormalizedStdNormalScoreVal_pure logZ)))
          (table, input)).val)
      (fun _ => ksdVal) := by
  have scoreEq : (fun z : Fin 1 → Carrier => fun _ : Fin 1 =>
        ((unnormalizedStdNormalScoreVal logZ).eval base
          (unnormalizedStdNormalScoreVal_pure logZ) (⟨z 0, trivial⟩, ())).val) =
      fun z _ => neg (z 0) :=
    funext fun z => funext fun _ => unnormalizedStdNormalScoreVal_eval_eq_neg logZ ⟨z 0, trivial⟩
  refine rbfKsd1D_unbiased count hCount invVar (unnormalizedStdNormalScoreVal_pure logZ)
    (gaussian1DSamplerInterp μ ⟨1, by decide⟩) ?_
  rw [scoreEq]
  have h1 : selection.ofRat (1 : Rat) = one := ofRat_one
  have ksdInt1 : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability _ _).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal := by
    rwa [h1]
  exact hasRealIntegral_gaussian1DSampler_pair μ ⟨1, by decide⟩
    (f := fun x y => steinKernel (fun z _ => neg (z 0)) (rbfKernelPrec 1 (selection.ofRat invVar.val))
      (vec1 x) (vec1 y)) ksdMeas ksdInt1

/-- Certified `Unbiased` λCh 1D IMQ KSD² U-statistic estimator whose score is
extracted automatically from `unnormalizedStdNormalProg logZ` via
`PositiveLogDensity` (`RePPL.Inference.Density.Log`) + `ADEV/Reverse`. -/
@[trust_claim] theorem unnormalizedStdNormal_imqKsd1D_unbiased (logZ : Rat) (count : Nat)
    (hCount : 2 ≤ count) (c : Domain.RatIn .positive) (μ : Rat) {ksdVal : Carrier}
    (ksdMeas : MeasurableMap (Space.product borel borel) borel
      (fun xy => steinKernel (fun z _ => neg (z 0))
        (imqKernel 1 (selection.ofRat c.val)
          (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr c.property))
        (vec1 xy.1) (vec1 xy.2)))
    (ksdInt : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) one) (Gaussian.law (selection.ofRat μ) one)
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability (selection.ofRat μ) one).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0))
        (imqKernel 1 (selection.ofRat c.val)
          (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr c.property))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal) :
    Unbiased (drawsFirstOrder count (gaussian1DSamplerInterp μ ⟨1, by decide⟩)).kernel
      (fun input table =>
        ((uStatisticVal count (imqSteinKernel1DVal c (unnormalizedStdNormalScoreVal logZ))).eval base
          (uStatisticVal_pure count FirstOrderContext.nil (Syntax.FirstOrder.real .all)
            (imqSteinKernel1DVal_pure c (unnormalizedStdNormalScoreVal_pure logZ)))
          (table, input)).val)
      (fun _ => ksdVal) := by
  have scoreEq : (fun z : Fin 1 → Carrier => fun _ : Fin 1 =>
        ((unnormalizedStdNormalScoreVal logZ).eval base
          (unnormalizedStdNormalScoreVal_pure logZ) (⟨z 0, trivial⟩, ())).val) =
      fun z _ => neg (z 0) :=
    funext fun z => funext fun _ => unnormalizedStdNormalScoreVal_eval_eq_neg logZ ⟨z 0, trivial⟩
  refine imqKsd1D_unbiased count hCount c (unnormalizedStdNormalScoreVal_pure logZ)
    (gaussian1DSamplerInterp μ ⟨1, by decide⟩) ?_
  rw [scoreEq]
  have h1 : selection.ofRat (1 : Rat) = one := ofRat_one
  have ksdInt1 : HasRealIntegral
      (Measure.prod (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Gaussian.law (selection.ofRat μ) (selection.ofRat (1 : Rat)))
        (Measure.SFinite.ofFinite (Gaussian.law_isProbability _ _).to_finite))
      (fun xy => steinKernel (fun z _ => neg (z 0))
        (imqKernel 1 (selection.ofRat c.val)
          (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr c.property))
        (vec1 xy.1) (vec1 xy.2))
      ksdVal := by
    rwa [h1]
  exact hasRealIntegral_gaussian1DSampler_pair μ ⟨1, by decide⟩
    (f := fun x y => steinKernel (fun z _ => neg (z 0))
      (imqKernel 1 (selection.ofRat c.val)
        (by rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr c.property))
      (vec1 x) (vec1 y)) ksdMeas ksdInt1

end RePPL.Inference.ADEV.Stein

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
