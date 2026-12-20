module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Log.Request
public import RePPL.Inference.Density.Log.Rules
public import RePPL.Inference.Density.Distributions.Law
public import RePPL.Inference.Density.Densities.Categorical
public import RePPL.Distributions.Normal.LogDensity
public import RePPL.Distributions.Prelude.Uniform
public import RePPL.Distributions.Functions.LogComplement
public import RePPL.Ch.Surface.Derived.Bool
public import Probability.Measure.Real.Affine
public import Probability.Measure.Uniform
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.Tactic
import Probability.Real.Grind
meta import RePPL.Inference.Core.Rules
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

namespace RePPL.Inference.Density.Log.Distributions

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Measure.Real (Carrier borel volume volumeSFinite unitSet unitInclusion
  unitInclusion_measurable uniform01 uniform01_map_unitInclusion map_volume_affine
  affine_measurable volume_singleton measurable_singleton measurable_ioo measurable_icc)
open Probability.Real (ENNReal NNReal)
open Probability.Real.Construction
open Probability.Analysis (exp exp_positive exp_add exp_neg exp_zero exp_log log_exp pi
  pi_positive)
open Probability.Analysis.Logarithm (logIntegral)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityAt lebesgueLaw)
open Density.Distributions.Law (positiveLaw unitIntervalLaw boolLaw normalEnv normalBaseAt
  gaussianBaseAt gaussianDirectBaseAt exponentialBaseAt gammaBaseAt gammaRatioBaseAt betaBaseAt
  bernoulliBaseAt)
open Density.Log (expPos expLog expPos_apply expPos_zero expLog_inl expLog_inr RealScalar LogScalar
  positiveLogDensityAt logDensityAt toLogDensity posReindex logReindex substPosAt substLogAt)
open Density.Log.Rules (indexCountingLaw)

/-- Rank for primitive distribution log-density rules. -/
def distributionLogDensityRank : Core.Rules.PolicyRank := { category := .exact, value := 1300 }

section Helpers

variable {context : Ctx} {result : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade : Grade}

/-- Upgrade a scalar `densityAt` answer to a `positiveLogDensityAt` answer
given a pure `RealScalar` whose exponential matches the delivered density. -/
@[macro_inline, trust_claim] def posOfDensityAt {program : Code context grade result}
    {reference : X.Carrier → SFinite.Law (space result)}
    (base : Core.Law.LawAnswer (densityAt encode result reference) program)
    (logExh : RealScalar (result :: context))
    (agrees : ∀ x value,
      expPos (logExh.eval (value, encode x)) = ENNReal.finite (base.exhibit.eval (value, encode x))) :
    Core.Law.LawAnswer (positiveLogDensityAt encode result reference) program where
  exhibit := logExh
  holds := ⟨base.target, base.witness, base.denotation, base.satisfaction,
    fun x value => (agrees x value).trans (base.realization x value)⟩

/-- Upgrade a scalar `densityAt` answer to a `logDensityAt` answer given a pure
`LogScalar` whose `expLog` matches the delivered density. -/
@[macro_inline, trust_claim] def logOfDensityAt {program : Code context grade result}
    {reference : X.Carrier → SFinite.Law (space result)}
    (base : Core.Law.LawAnswer (densityAt encode result reference) program)
    (logExh : LogScalar (result :: context))
    (agrees : ∀ x value,
      expLog (logExh.eval (value, encode x)) = ENNReal.finite (base.exhibit.eval (value, encode x))) :
    Core.Law.LawAnswer (logDensityAt encode result reference) program where
  exhibit := logExh
  holds := ⟨base.target, base.witness, base.denotation, base.satisfaction,
    fun x value => (agrees x value).trans (base.realization x value)⟩

/-- Evaluating a `RealScalar` at a first-order carried environment agrees with
raw `Phrase.eval base`. -/
@[trust_claim] theorem realScalar_eval_ofAtomic {ctx : Ctx} (env : FirstOrderContext ctx)
    (scalar : RealScalar ctx) (raw : Env base ctx) :
    scalar.eval (ofAtomicEnvironmentHom env raw) = scalar.value.eval base scalar.executable raw :=
  Safe.FirstOrder.toAtomic_meaning_ofAtomic env (.real .all) scalar.value scalar.executable
    scalar.safe raw

/-- Evaluating a `LogScalar` at a first-order carried environment agrees with
raw `Phrase.eval base`. -/
@[trust_claim] theorem logScalar_eval_ofAtomic {ctx : Ctx} (env : FirstOrderContext ctx)
    (scalar : LogScalar ctx) (raw : Env base ctx) :
    Space.Comparison.toAtomic (.sum .unit (.real .all))
        (scalar.eval (ofAtomicEnvironmentHom env raw)) =
      scalar.value.eval base scalar.executable raw :=
  Safe.FirstOrder.toAtomic_meaning_ofAtomic env (.sum .unit (.real .all)) scalar.value
    scalar.executable scalar.safe raw

/-- Raw evaluation of `expLog` on `(Unit ⊕ ℝ).denote base`. -/
noncomputable def expLogRaw (v : (Ty.sum .unit (.real .all)).denote base) : ENNReal :=
  match v with
  | .inl _ => ENNReal.zero
  | .inr r => expPos r

@[trust_claim] theorem expLogRaw_inl (u : (Ty.unit).denote base) : expLogRaw (.inl u) = ENNReal.zero := rfl

@[trust_claim] theorem expLogRaw_inr (r : (Ty.real .all).denote base) : expLogRaw (.inr r) = expPos r := rfl

/-- Evaluating `expLog` agrees with `expLogRaw` after `toAtomic` on `Unit ⊕ ℝ`. -/
@[trust_claim] theorem expLog_eq_raw (v : (space (.sum .unit (.real .all))).Carrier) :
    expLog v = expLogRaw (Space.Comparison.toAtomic (.sum .unit (.real .all)) v) := by
  cases v with
  | inl u =>
      cases u
      rfl
  | inr r => rfl

end Helpers

section NormalAndGaussian

@[trust_claim] def normalLogAt {ctx : Ctx} (mean : ctx ⊢ ℝ) (variance : ctx ⊢ ℝ>0)
    (point : ctx ⊢ ℝ) : ctx ⊢ ℝ :=
  ch% -((point - mean)² / ((2 : ℝ>0) * variance)) -
    log ((2 : ℝ>0) * (π : ℝ>0) * variance) / (2 : ℝ>0)

/-- Direct strictly-positive quadratic log-density of `normal μ σ` at `x` in `ℝ`:
`-((x - μ) * (x - μ)) / (2 * (σ * σ)) - log (2 * π * (σ * σ)) / 2`, with no
`log(exp(...))` round-trip. -/
@[trust_claim] def normalLogDensityVal :
    Val [.real .all, .real .positive, .real .all] (.real .all) :=
  ch% mean, sigma, point ⊢ normalLogAt mean (sigma²) point

/-- Direct strictly-positive quadratic log-density of `gaussian (μ, v)` at `x` in `ℝ`:
`-((x - μ) * (x - μ)) / (2 * v) - log (2 * π * v) / 2`, with no `log(exp(...))`. -/
@[trust_claim] def gaussianLogDensityVal :
    Val [.real .all, RePPL.Distributions.Normal.Polar.Proposal.parameterType] (.real .all) :=
  ch% parameters, point ⊢ normalLogAt parameters.1 parameters.2 point

/-- Evaluating `normalLogDensityVal` equals `Normal.LogDensity.logDensity` at
variance `σ * σ`. -/
@[trust_claim] theorem normalLogDensityVal_eval (x : base.Refined .all)
    (sigma : base.Refined .positive) (mu : base.Refined .all) :
    (normalLogDensityVal.eval base rfl (x, sigma, mu, ())).val =
      RePPL.Distributions.Normal.LogDensity.logDensity x.val mu.val
        (Dedekind.mul sigma.val sigma.val) := by
  simp only [normalLogDensityVal, normalLogAt, RePPL.Distributions.Normal.LogDensity.logDensity,
    phrase_eval, UnaryOp.eval, BinaryOp.eval, NullaryOp.eval, LiteralForm.denote, Var.get]
  rfl

/-- Evaluating `gaussianLogDensityVal` equals `Normal.LogDensity.logDensity`. -/
@[trust_claim] theorem gaussianLogDensityVal_eval (x : base.Refined .all)
    (mu : base.Refined .all) (variance : base.Refined .positive) :
    (gaussianLogDensityVal.eval base rfl (x, (mu, variance), ())).val =
      RePPL.Distributions.Normal.LogDensity.logDensity x.val mu.val variance.val := by
  simp only [gaussianLogDensityVal, normalLogAt, RePPL.Distributions.Normal.LogDensity.logDensity,
    phrase_eval, UnaryOp.eval, BinaryOp.eval, NullaryOp.eval, LiteralForm.denote, Var.get]
  rfl

/-- Closed strictly-positive quadratic log-density answer for `Prelude.Normal.normal`
against Lebesgue measure on `ℝ` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def normalBasePositiveLogAt :
    Core.Law.LawAnswer
      (positiveLogDensityAt (Hom.identity (environment [.real .positive, .real .all]))
        (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Prelude.Normal.normal := by
  have logPure : Core.Pure normalLogDensityVal := rfl
  let logExh : RealScalar [.real .all, .real .positive, .real .all] := ⟨normalLogDensityVal, logPure⟩
  refine posOfDensityAt normalBaseAt logExh fun params x => ?_
  obtain ⟨sigma, mu, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .all) normalEnv
  let baseExh : Exact.Law.Continuous.Law.Scalar [.real .all, .real .positive, .real .all] :=
    normalBaseAt.exhibit
  change expPos (logExh.eval (ofAtomicEnvironmentHom env (x, sigma, mu, ()))) =
    ENNReal.finite (baseExh.eval (ofAtomicEnvironmentHom env (x, sigma, mu, ())))
  rw [realScalar_eval_ofAtomic env logExh (x, sigma, mu, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env baseExh (x, sigma, mu, ()),
    expPos_apply, normalLogDensityVal_eval x sigma mu,
    RePPL.Distributions.Normal.LogDensity.logDensity_eq x.val mu.val
      (Dedekind.mul sigma.val sigma.val) (Dedekind.mul_positive sigma.property sigma.property),
    exp_log _ (Probability.Analysis.Gaussian.density_positive mu.val
      (Dedekind.mul sigma.val sigma.val) (Dedekind.mul_positive sigma.property sigma.property)
      x.val)]
  let d := Probability.Analysis.Gaussian.density mu.val (Dedekind.mul sigma.val sigma.val) x.val
  have toFin : ENNReal.ofReal d.toReal = ENNReal.finite d :=
    ENNReal.ofReal_of_nonnegative d.property
  rw [toFin]
  have ev := RePPL.Distributions.Normal.Likelihood.normalDensity_eval rfl x sigma mu
  have exhEq : baseExh.value.eval base baseExh.executable (x, sigma, mu, ()) = d := by
    change Phrase.eval base
        (.unary (.widen (e := .nonneg) rfl) RePPL.Distributions.Normal.Likelihood.normalDensity)
        rfl (x, sigma, mu, ()) = _
    simp only [phrase_eval]
    exact ev
  exact congrArg ENNReal.finite exhEq.symm

/-- Closed strictly-positive quadratic log-density answer for `gaussian` against
Lebesgue measure on `ℝ` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def gaussianBasePositiveLogAt :
    Core.Law.LawAnswer
      (positiveLogDensityAt
        (Hom.identity (environment [RePPL.Distributions.Normal.Polar.Proposal.parameterType]))
        (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian := by
  have logPure : Core.Pure gaussianLogDensityVal := rfl
  let logExh : RealScalar [.real .all, RePPL.Distributions.Normal.Polar.Proposal.parameterType] :=
    ⟨gaussianLogDensityVal, logPure⟩
  refine posOfDensityAt gaussianBaseAt logExh fun params x => ?_
  obtain ⟨⟨mu, variance⟩, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .all)
    RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment
  let baseExh : Exact.Law.Continuous.Law.Scalar
      [.real .all, RePPL.Distributions.Normal.Polar.Proposal.parameterType] :=
    gaussianBaseAt.exhibit
  change expPos (logExh.eval (ofAtomicEnvironmentHom env (x, (mu, variance), ()))) =
    ENNReal.finite (baseExh.eval (ofAtomicEnvironmentHom env (x, (mu, variance), ())))
  rw [realScalar_eval_ofAtomic env logExh (x, (mu, variance), ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env baseExh (x, (mu, variance), ()),
    expPos_apply, gaussianLogDensityVal_eval x mu variance,
    RePPL.Distributions.Normal.LogDensity.logDensity_eq x.val mu.val variance.val variance.property,
    exp_log _ (Probability.Analysis.Gaussian.density_positive mu.val variance.val
      variance.property x.val)]
  let d := Probability.Analysis.Gaussian.density mu.val variance.val x.val
  have toFin : ENNReal.ofReal d.toReal = ENNReal.finite d :=
    ENNReal.ofReal_of_nonnegative d.property
  rw [toFin]
  have densEv := Density.Densities.Gaussian.gaussianWeightValue_eval
    (RePPL.Distributions.Normal.Density.gaussianPoint
      (environment := RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment))
    RePPL.Distributions.Normal.Density.gaussianHeadMean
    RePPL.Distributions.Normal.Density.gaussianHeadVariance
    (x, (mu, variance), ())
  rw [RePPL.Distributions.Normal.Density.gaussianPoint_eval
    (environment := RePPL.Distributions.Normal.Polar.Family.Kernel.parameterEnvironment)] at densEv
  simp only [RePPL.Distributions.Normal.Density.gaussianHeadMean,
    RePPL.Distributions.Normal.Density.gaussianHeadVariance, Exact.Plan.ChurchValue.eval,
    phrase_eval, Var.get] at densEv
  exact congrArg ENNReal.finite densEv.symm

/-- Closed strictly-positive quadratic log-density answer for `gaussianDirect`
against Lebesgue measure on `ℝ` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def gaussianDirectBasePositiveLogAt :
    Core.Law.LawAnswer
      (positiveLogDensityAt
        (Hom.identity (environment [RePPL.Distributions.Normal.Polar.Proposal.parameterType]))
        (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Normal.Direct.Code.gaussianDirect := by
  have logPure : Core.Pure gaussianLogDensityVal := rfl
  let logExh : RealScalar [.real .all, RePPL.Distributions.Normal.Polar.Proposal.parameterType] :=
    ⟨gaussianLogDensityVal, logPure⟩
  refine posOfDensityAt gaussianDirectBaseAt logExh fun params x => ?_
  obtain ⟨⟨mu, variance⟩, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .all)
    RePPL.Distributions.Normal.Direct.Code.parameterEnvironment
  let baseExh : Exact.Law.Continuous.Law.Scalar
      [.real .all, RePPL.Distributions.Normal.Polar.Proposal.parameterType] :=
    gaussianDirectBaseAt.exhibit
  change expPos (logExh.eval (ofAtomicEnvironmentHom env (x, (mu, variance), ()))) =
    ENNReal.finite (baseExh.eval (ofAtomicEnvironmentHom env (x, (mu, variance), ())))
  rw [realScalar_eval_ofAtomic env logExh (x, (mu, variance), ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env baseExh (x, (mu, variance), ()),
    expPos_apply, gaussianLogDensityVal_eval x mu variance,
    RePPL.Distributions.Normal.LogDensity.logDensity_eq x.val mu.val variance.val variance.property,
    exp_log _ (Probability.Analysis.Gaussian.density_positive mu.val variance.val
      variance.property x.val)]
  let d := Probability.Analysis.Gaussian.density mu.val variance.val x.val
  have toFin : ENNReal.ofReal d.toReal = ENNReal.finite d :=
    ENNReal.ofReal_of_nonnegative d.property
  rw [toFin]
  have densEv := Density.Densities.Gaussian.gaussianWeightValue_eval
    (RePPL.Distributions.Normal.Density.gaussianPoint
      (environment := RePPL.Distributions.Normal.Direct.Code.parameterEnvironment))
    RePPL.Distributions.Normal.Density.gaussianHeadMean
    RePPL.Distributions.Normal.Density.gaussianHeadVariance
    (x, (mu, variance), ())
  rw [RePPL.Distributions.Normal.Density.gaussianPoint_eval
    (environment := RePPL.Distributions.Normal.Direct.Code.parameterEnvironment)] at densEv
  simp only [RePPL.Distributions.Normal.Density.gaussianHeadMean,
    RePPL.Distributions.Normal.Density.gaussianHeadVariance, Exact.Plan.ChurchValue.eval,
    phrase_eval, Var.get] at densEv
  exact congrArg ENNReal.finite densEv.symm

end NormalAndGaussian

section GammaAndBeta

/-- Closed strictly-positive log-density answer for `Gamma.Code.gamma` against
Lebesgue measure on `ℝ>0` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def gammaBasePositiveLogAt :
    Core.Law.LawAnswer
      (positiveLogDensityAt (Hom.identity (environment [.real .positive, .real .positive]))
        (.real .positive) (fun _ => positiveLaw))
      RePPL.Distributions.Gamma.Code.gamma := by
  have logPure : Core.Pure Density.Distributions.GammaRealizer.gammaLogDensity := rfl
  let logExh : RealScalar [.real .positive, .real .positive, .real .positive] :=
    ⟨Density.Distributions.GammaRealizer.gammaLogDensity, logPure⟩
  refine posOfDensityAt gammaBaseAt logExh fun params point => ?_
  obtain ⟨rate, shape, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .positive) RePPL.Distributions.Gamma.Code.gammaEnvironment
  let baseExh : Exact.Law.Continuous.Law.Scalar [.real .positive, .real .positive, .real .positive] :=
    gammaBaseAt.exhibit
  change expPos (logExh.eval (ofAtomicEnvironmentHom env (point, rate, shape, ()))) =
    ENNReal.finite (baseExh.eval (ofAtomicEnvironmentHom env (point, rate, shape, ())))
  rw [realScalar_eval_ofAtomic env logExh (point, rate, shape, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env baseExh (point, rate, shape, ()),
    expPos_apply,
    Density.Distributions.GammaRealizer.gammaLogDensity_realizes rfl point rate shape,
    exp_log _ (Density.Distributions.GammaRealizer.density_toReal_positive shape.property
      rate.property point.property)]
  let d := Probability.Analysis.Gamma.density shape.val rate.val point.val
  have toFin : ENNReal.ofReal d.toReal = ENNReal.finite d :=
    ENNReal.ofReal_of_nonnegative d.property
  rw [toFin]
  have densEv := Density.Distributions.GammaRealizer.density_eval
    (environment := RePPL.Distributions.Gamma.Code.gammaEnvironment)
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    point (rate, shape, ())
  simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at densEv
  exact congrArg ENNReal.finite densEv.symm

/-- Extended log-density value (`Unit ⊕ ℝ`) for `Beta.Code.gammaRatio` on `ℝ>0`:
`inl ()` for `x ≥ 1`, and `inr ((a-1) log x + (b-1) log1p(-x) - logBeta a b)` on
`(0, 1)`. -/
@[trust_claim] def gammaRatioLogDensityVal :
    Val [.real .positive, .real .positive, .real .positive] (.sum .unit (.real .all)) :=
  ch% first, second, point ⊢
    match toAboveMinusOne? (-toReal point) with
    | none => none
    | some gap => some (Density.Distributions.BetaRealizer.logDensityValue first second)

/-- Extended log-density value (`Unit ⊕ ℝ`) for `Beta.Code.beta` on `𝕀`:
`inl ()` at the boundary `{0, 1}`, and `inr ((a-1) log x + (b-1) log1p(-x) - logBeta a b)`
on `(0, 1)`. -/
@[trust_claim] def betaLogDensityVal :
    Val [.real .unitInterval, .real .positive, .real .positive] (.sum .unit (.real .all)) :=
  ch% first, second, value ⊢
    match toPositive? (toReal value) with
    | none => none
    | some point =>
      match toAboveMinusOne? (-toReal point) with
      | none => none
      | some gap => some (Density.Distributions.BetaRealizer.logDensityValue first second)

/-- Closed extended log-density answer for `Beta.Code.gammaRatio` against
Lebesgue measure on `ℝ>0` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def gammaRatioBaseLogAt :
    Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment [.real .positive, .real .positive]))
        (.real .positive) (fun _ => positiveLaw))
      RePPL.Distributions.Beta.Code.gammaRatio := by
  have logPure : Core.Pure gammaRatioLogDensityVal := rfl
  let logExh : LogScalar [.real .positive, .real .positive, .real .positive] :=
    ⟨gammaRatioLogDensityVal, logPure⟩
  refine logOfDensityAt gammaRatioBaseAt logExh fun params point => ?_
  obtain ⟨second, first, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .positive) RePPL.Distributions.Beta.Code.betaEnvironment
  change expLog (logExh.eval (ofAtomicEnvironmentHom env (point, second, first, ()))) =
    ENNReal.finite (gammaRatioBaseAt.exhibit.eval
      (ofAtomicEnvironmentHom env (point, second, first, ())))
  rw [expLog_eq_raw,
    logScalar_eval_ofAtomic env logExh (point, second, first, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env gammaRatioBaseAt.exhibit
      (point, second, first, ())]
  have densEv := Density.Distributions.BetaRealizer.density_eval
    (environment := RePPL.Distributions.Beta.Code.betaEnvironment)
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    point (second, first, ())
  simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at densEv
  rw [show ENNReal.finite (gammaRatioBaseAt.exhibit.value.eval base
      gammaRatioBaseAt.exhibit.executable (point, second, first, ())) =
      Probability.Analysis.Beta.density first.val second.val point.val from densEv]
  change expLogRaw (gammaRatioLogDensityVal.eval base logPure (point, second, first, ())) = _
  simp only [gammaRatioLogDensityVal, phrase_eval, UnaryOp.eval, Var.get]
  by_cases inside : Dedekind.lt Dedekind.zero (Dedekind.sub Dedekind.one point.val)
  · have chosen : base.classify .aboveMinusOne (base.neg point.val) =
        .inr ⟨Dedekind.neg point.val,
          (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩ :=
      Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .aboveMinusOne)
        ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside)
    rw [chosen]
    dsimp only
    rw [expLogRaw_inr, expPos_apply]
    have logEv := Density.Distributions.BetaRealizer.logDensityValue_eval
      (environment := RePPL.Distributions.Beta.Code.betaEnvironment)
      ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
      ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
      rfl ⟨Dedekind.neg point.val,
        (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩
      point (second, first, ())
    simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at logEv
    rw [logEv, ← Dedekind.sub_eq_add_neg,
      Density.Distributions.BetaRealizer.density_of_inside first.property second.property
        point.property inside]
  · have chosen : base.classify .aboveMinusOne (base.neg point.val) = .inl () :=
      Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .aboveMinusOne) fun holds =>
        inside ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mp holds)
    rw [chosen]
    dsimp only
    rw [expLogRaw_inl, Density.Distributions.BetaRealizer.density_of_outside _ _ inside]

/-- Closed extended log-density answer for `Beta.Code.beta` against Lebesgue
measure on `𝕀` (no `log(exp(...))`, returning `inl ()` at `{0, 1}`). -/
@[trust_claim] noncomputable def betaBaseLogAt :
    Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment [.real .positive, .real .positive]))
        (.real .unitInterval) (fun _ => unitIntervalLaw))
      RePPL.Distributions.Beta.Code.beta := by
  have logPure : Core.Pure betaLogDensityVal := rfl
  let logExh : LogScalar [.real .unitInterval, .real .positive, .real .positive] :=
    ⟨betaLogDensityVal, logPure⟩
  refine logOfDensityAt betaBaseAt logExh fun params point => ?_
  obtain ⟨second, first, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .unitInterval)
    RePPL.Distributions.Beta.Code.betaEnvironment
  change expLog (logExh.eval (ofAtomicEnvironmentHom env (point, second, first, ()))) =
    ENNReal.finite (betaBaseAt.exhibit.eval (ofAtomicEnvironmentHom env (point, second, first, ())))
  rw [expLog_eq_raw,
    logScalar_eval_ofAtomic env logExh (point, second, first, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env betaBaseAt.exhibit (point, second, first, ())]
  have densEv := Density.Distributions.BetaRealizer.unitDensity_eval
    (environment := RePPL.Distributions.Beta.Code.betaEnvironment)
    ⟨.var (.tail .head), ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    point (second, first, ())
  simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at densEv
  rw [show ENNReal.finite (betaBaseAt.exhibit.value.eval base betaBaseAt.exhibit.executable
      (point, second, first, ())) =
      Probability.Analysis.Beta.density first.val second.val point.val from densEv]
  change expLogRaw (betaLogDensityVal.eval base logPure (point, second, first, ())) = _
  simp only [betaLogDensityVal, phrase_eval, UnaryOp.eval, Var.get]
  by_cases pos : Dedekind.lt Dedekind.zero point.val
  · have chosenPos : base.classify .positive point.val = .inr ⟨point.val, pos⟩ :=
      Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) pos
    rw [chosenPos]
    dsimp only
    by_cases inside : Dedekind.lt Dedekind.zero (Dedekind.sub Dedekind.one point.val)
    · have chosenGap : base.classify .aboveMinusOne (base.neg point.val) =
          .inr ⟨Dedekind.neg point.val,
            (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩ :=
        Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .aboveMinusOne)
          ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside)
      rw [chosenGap]
      dsimp only
      rw [expLogRaw_inr, expPos_apply]
      have logEv := Density.Distributions.BetaRealizer.logDensityValue_eval
        (environment := env)
        ⟨.var (.tail (.tail .head)),
          ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
        ⟨.var (.tail .head),
          ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
        rfl ⟨Dedekind.neg point.val,
          (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩
        ⟨point.val, pos⟩ (point, second, first, ())
      simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at logEv
      rw [logEv, ← Dedekind.sub_eq_add_neg,
        Density.Distributions.BetaRealizer.density_of_inside first.property second.property
          pos inside]
    · have chosenGap : base.classify .aboveMinusOne (base.neg point.val) = .inl () :=
        Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .aboveMinusOne) fun holds =>
          inside ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mp holds)
      rw [chosenGap]
      dsimp only
      rw [expLogRaw_inl, Density.Distributions.BetaRealizer.density_of_outside _ _ inside]
  · have chosenPos : base.classify .positive point.val = .inl () :=
      Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .positive) pos
    rw [chosenPos]
    dsimp only
    rw [expLogRaw_inl,
      Density.Distributions.BetaRealizer.density_of_nonpositive _ _ (by real_grind)]

end GammaAndBeta

section ExponentialAndBernoulli

/-- Extended log-density value (`Unit ⊕ ℝ`) for `Exponential.Code.exponential`
against Lebesgue measure on `ℝ`: `inr (log rate - rate * x)` for `0 < x` and
`inl ()` for `x ≤ 0`. -/
@[trust_claim] def exponentialLogDensityVal :
    Val [.real .all, .real .positive] (.sum .unit (.real .all)) :=
  ch% rate, point ⊢
    if 0 < point then some Density.Distributions.Exponential.exponentialLogDensity else none

/-- Closed extended log-density answer for `Exponential.Code.exponential`
against Lebesgue measure on `ℝ` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def exponentialBaseLogAt :
    Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment [.real .positive])) (.real .all)
        (fun _ => lebesgueLaw))
      RePPL.Distributions.Exponential.Code.exponential := by
  have logPure : Core.Pure exponentialLogDensityVal := rfl
  let logExh : LogScalar [.real .all, .real .positive] := ⟨exponentialLogDensityVal, logPure⟩
  refine logOfDensityAt exponentialBaseAt logExh fun params x => ?_
  obtain ⟨rate, ⟨⟩⟩ := params
  let env := FirstOrderContext.cons (.real .all) RePPL.Distributions.Exponential.Law.rateEnvironment
  change expLog (logExh.eval (ofAtomicEnvironmentHom env (x, rate, ()))) =
    ENNReal.finite (exponentialBaseAt.exhibit.eval (ofAtomicEnvironmentHom env (x, rate, ())))
  rw [expLog_eq_raw,
    logScalar_eval_ofAtomic env logExh (x, rate, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env exponentialBaseAt.exhibit (x, rate, ())]
  have densEv := Density.Distributions.Exponential.density_eval
    (environment := RePPL.Distributions.Exponential.Law.rateEnvironment)
    ⟨.var .head, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ (.real .positive) _ rfl⟩⟩
    x (rate, ())
  simp only [Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] at densEv
  rw [show ENNReal.finite (exponentialBaseAt.exhibit.value.eval base
      exponentialBaseAt.exhibit.executable (x, rate, ())) =
      ENNReal.finite (Probability.Analysis.Gamma.density Dedekind.one rate.val x.val) from densEv]
  change expLogRaw (exponentialLogDensityVal.eval base logPure (x, rate, ())) = _
  simp only [exponentialLogDensityVal, phrase_eval, BinaryOp.eval, LiteralForm.denote, Var.get]
  by_cases pos : Dedekind.lt Dedekind.zero x.val
  · have test : base.lt (base.rat 0) x.val = true := by
      show Measure.boolIndicator (fun pt => Dedekind.lt pt x.val) (Dedekind.selection.ofRat 0) = true
      simp only [Measure.boolIndicator, decide_eq_true_eq]
      rw [Dedekind.ofRat_zero]
      exact pos
    rw [test]
    dsimp only
    rw [expLogRaw_inr, expPos_apply,
      Density.Distributions.Exponential.exponentialLogDensity_realizes rfl rate pos,
      exp_log _ (Density.Distributions.GammaRealizer.density_toReal_positive
        Dedekind.one_positive rate.property pos)]
    exact ENNReal.ofReal_of_nonnegative (Probability.Analysis.Gamma.density Dedekind.one
      rate.val x.val).property
  · have test : base.lt (base.rat 0) x.val = false := by
      show Measure.boolIndicator (fun pt => Dedekind.lt pt x.val) (Dedekind.selection.ofRat 0) = false
      simp only [Measure.boolIndicator, decide_eq_false_iff_not]
      rw [Dedekind.ofRat_zero]
      exact pos
    rw [test]
    dsimp only
    rw [expLogRaw_inl,
      Probability.Analysis.Gamma.density_of_nonpositive Dedekind.one rate.val (by real_grind)]
    rfl

/-- Extended log-density value (`Unit ⊕ ℝ`) for `Bernoulli.bernoulli`:
`true ↦ log p` (or `inl ()` at `p = 0`),
`false ↦ log1p (-p)` (or `inl ()` at `p = 1`). -/
@[trust_claim] def bernoulliLogDensityVal :
    Val [.bool, .real .unitInterval] (.sum .unit (.real .all)) :=
  ch% probability, outcome ⊢
    if outcome then
      match toPositive? (toReal probability) with
      | none => none
      | some p => some (log p)
    else
      match toAboveMinusOne? (-toReal probability) with
      | none => none
      | some negP => some (log1p negP)

/-- Closed extended log-density answer for `Prelude.Bernoulli.bernoulli`
against counting measure on `𝔹` (no `log(exp(...))`). -/
@[trust_claim] noncomputable def bernoulliBaseLogAt :
    Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment [.real .unitInterval])) .bool (fun _ => boolLaw))
      RePPL.Distributions.Prelude.Bernoulli.bernoulli := by
  have logPure : Core.Pure bernoulliLogDensityVal := rfl
  let logExh : LogScalar [.bool, .real .unitInterval] := ⟨bernoulliLogDensityVal, logPure⟩
  refine logOfDensityAt bernoulliBaseAt logExh fun params b => ?_
  obtain ⟨p, ⟨⟩⟩ := params
  let bernEnv : FirstOrderContext [.real .unitInterval] := ⟨.real .unitInterval, True.intro⟩
  let env := FirstOrderContext.cons .bool bernEnv
  change expLog (logExh.eval (ofAtomicEnvironmentHom env (b, p, ()))) =
    ENNReal.finite (bernoulliBaseAt.exhibit.eval (ofAtomicEnvironmentHom env (b, p, ())))
  rw [expLog_eq_raw,
    logScalar_eval_ofAtomic env logExh (b, p, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic env bernoulliBaseAt.exhibit (b, p, ())]
  change expLogRaw (bernoulliLogDensityVal.eval base logPure (b, p, ())) =
    ENNReal.finite (bernoulliBaseAt.exhibit.value.eval base bernoulliBaseAt.exhibit.executable
      (b, p, ()))
  simp only [bernoulliLogDensityVal, bernoulliBaseAt, phrase_eval, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote, Var.get]
  cases b with
  | true =>
      dsimp only
      by_cases pos : Dedekind.lt Dedekind.zero p.val
      · have chosen : base.classify .positive p.val = .inr ⟨p.val, pos⟩ :=
          Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) pos
        rw [chosen]
        dsimp only
        rw [expLogRaw_inr, expPos_apply]
        change ENNReal.ofReal (exp (logIntegral p.val)) = ENNReal.finite ⟨p.val, p.property.1⟩
        rw [exp_log p.val pos]
        exact ENNReal.ofReal_of_nonnegative p.property.1
      · have chosen : base.classify .positive p.val = .inl () :=
          Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .positive) pos
        have zeroVal : p.val = Dedekind.zero := by
          have hge := p.property.1
          real_grind
        rw [chosen]
        dsimp only
        rw [expLogRaw_inl]
        have zeroNN : (⟨p.val, p.property.1⟩ : NNReal) = NNReal.zero := NNReal.ext zeroVal
        exact (congrArg ENNReal.finite zeroNN).symm
  | false =>
      dsimp only
      by_cases gap : Dedekind.lt Dedekind.zero (Dedekind.sub Dedekind.one p.val)
      · have chosen : base.classify .aboveMinusOne (base.neg p.val) =
            .inr ⟨Dedekind.neg p.val,
              (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff p.val).mpr gap⟩ :=
          Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .aboveMinusOne)
            ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff p.val).mpr gap)
        rw [chosen]
        dsimp only
        rw [expLogRaw_inr, expPos_apply]
        change ENNReal.ofReal (exp (logIntegral (Dedekind.add (Dedekind.selection.ofRat 1)
            (Dedekind.neg p.val)))) =
          ENNReal.finite (NNReal.ofReal (Dedekind.sub (Dedekind.selection.ofRat 1) p.val))
        rw [Dedekind.ofRat_one, ← Dedekind.sub_eq_add_neg, exp_log _ gap]
        rfl
      · have chosen : base.classify .aboveMinusOne (base.neg p.val) = .inl () :=
          Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .aboveMinusOne) fun holds =>
            gap ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff p.val).mp holds)
        have zeroGap : Dedekind.sub Dedekind.one p.val = Dedekind.zero := by
          have hle := p.property.2
          real_grind
        rw [chosen]
        dsimp only
        rw [expLogRaw_inl]
        change ENNReal.zero =
          ENNReal.finite (NNReal.ofReal (Dedekind.sub (Dedekind.selection.ofRat 1) p.val))
        rw [Dedekind.ofRat_one, zeroGap, NNReal.ofReal_zero]
        rfl

/-- Extended log-density answer for `Code.flip threshold` in any context against
Boolean counting measure `boolLaw`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def flipLogDensityAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} (threshold : Domain.RatIn .unitInterval) :
    Core.Law.LawAnswer (logDensityAt encode .bool (fun _ => boolLaw))
      (Code.flip (context := context) threshold) :=
  substLogAt (encode := encode) bernoulliBaseLogAt
    (fun {_} v => match v with
      | .head => .rat .unitInterval threshold
      | .tail v => nomatch v)
    (fun {_} v => match v with
      | .head => rfl
      | .tail v => nomatch v)

/-- Strictly-positive log-density answer for `Code.flip threshold` when
`0 < threshold < 1`, delivering pure `if b then log threshold else log (1 - threshold)`
in `ℝ` (no sum branch, no `log(exp(...))`). -/
@[trust_claim] noncomputable def flipPositiveLogDensityAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} (threshold : Domain.RatIn .unitInterval)
    (pos : Domain.HoldsRat .positive threshold.val = true)
    (belowOne : Domain.HoldsRat .positive (1 - threshold.val) = true) :
    Core.Law.LawAnswer (positiveLogDensityAt encode .bool (fun _ => boolLaw))
      (Code.flip (context := context) threshold) := by
  let logVal : Val (.bool :: context) (.real .all) :=
    .ite (.var .head)
      (.unary .log (.rat .positive ⟨threshold.val, pos⟩))
      (.unary .log (.rat .positive ⟨1 - threshold.val, belowOne⟩))
  have logPure : Core.Pure logVal := rfl
  let baseLog := flipLogDensityAt (encode := encode) threshold
  refine ⟨⟨logVal, logPure⟩, baseLog.target, baseLog.witness, baseLog.denotation,
    baseLog.satisfaction, fun x b => ?_⟩
  refine Eq.trans ?_ (baseLog.realization x b)
  let logSafe : Safe logVal Set.univ := Safe.of_pure logPure Set.univ
  have posVal : Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat threshold.val) := by
    rw [← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff 0 threshold.val).mpr (Domain.holdsRat_positive pos)
  have gapVal : Dedekind.lt Dedekind.zero
      (Dedekind.sub Dedekind.one (Dedekind.selection.ofRat threshold.val)) := by
    rw [← Dedekind.ofRat_one, ← Dedekind.ofRat_sub, ← Dedekind.ofRat_zero]
    exact (Dedekind.ofRat_lt_iff 0 (1 - threshold.val)).mpr (Domain.holdsRat_positive belowOne)
  have geZeroVal : Dedekind.le Dedekind.zero (Dedekind.selection.ofRat threshold.val) := by
    real_grind
  have leOneVal : Dedekind.le (Dedekind.selection.ofRat threshold.val) Dedekind.one := by
    real_grind
  let pRef : base.Refined .unitInterval :=
    ⟨Dedekind.selection.ofRat threshold.val, ⟨geZeroVal, leOneVal⟩⟩
  let sub : Substitution [.real .unitInterval] context := fun {_} v =>
    match v with
    | .head => .rat .unitInterval threshold
    | .tail v => nomatch v
  have liftSafe : ∀ {t : Ty} (v : Var [.bool, .real .unitInterval] t),
      Safe (Substitution.lift (bound := .bool) sub v) Set.univ := by
    intro t v
    cases v with
    | head => exact Safe.var _
    | tail rest =>
        cases rest with
        | head => exact Safe.rename _ (Renaming.weaken .bool) (Safe.literal _ _)
        | tail empty => exact nomatch empty
  let baseExh : LogScalar (.bool :: context) := baseLog.exhibit
  let bernExh : LogScalar [.bool, .real .unitInterval] := bernoulliBaseLogAt.exhibit
  have evalSub : baseExh.eval (b, encode x) = bernExh.eval (b, pRef, ()) :=
    Safe.Meaning.subst_at bernExh.value bernExh.safe (Substitution.lift (bound := .bool) sub)
      liftSafe baseExh.safe (b, encode x) (b, pRef, ()) fun v => by
        cases v with
        | head =>
            exact Safe.Values.var_apply (context := .bool :: context) .head (Safe.var _) (b, encode x)
        | tail rest =>
            cases rest with
            | head =>
                change Safe.Meaning.meaning ((Val.rat .unitInterval threshold).weaken .bool)
                    (Safe.rename _ (Renaming.weaken .bool) (Safe.literal _ _)) (b, encode x) = pRef
                rw [Safe.Meaning.weaken _ (Safe.literal _ _) _ b (encode x), Safe.Rules.literal_apply]
                rfl
            | tail empty => exact nomatch empty
  change expPos (Safe.Meaning.meaning logVal logSafe (b, encode x)) =
    expLog (baseExh.eval (b, encode x))
  rw [evalSub]
  let bernEnv : FirstOrderContext [.real .unitInterval] := ⟨.real .unitInterval, True.intro⟩
  let env := FirstOrderContext.cons .bool bernEnv
  have rawEq : (b, (pRef, ())) = ofAtomicEnvironmentHom env (b, pRef, ()) := rfl
  rw [rawEq, expLog_eq_raw, logScalar_eval_ofAtomic env bernExh (b, pRef, ())]
  rw [Safe.Values.ite_apply _ _ _ logSafe (Safe.var _)
      (Safe.unary .log (Safe.literal _ _)) (Safe.unary .log (Safe.literal _ _)) (b, encode x),
    Safe.Values.var_apply]
  change expPos _ = expLogRaw (bernoulliLogDensityVal.eval base bernExh.executable (b, pRef, ()))
  simp only [bernoulliLogDensityVal, phrase_eval, UnaryOp.eval, Var.get]
  cases b with
  | true =>
      change expPos (Safe.Meaning.meaning
          (.unary .log (.rat .positive ⟨threshold.val, pos⟩) : Val (.bool :: context) (.real .all))
          (Safe.unary .log (Safe.literal _ _)) (true, encode x)) = _
      rw [Safe.Values.unary_apply _ _ _ (Safe.literal _ _), Safe.Rules.literal_apply]
      have chosen : base.classify .positive pRef.val = .inr ⟨pRef.val, posVal⟩ :=
        Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) posVal
      rw [chosen]
      rfl
  | false =>
      change expPos (Safe.Meaning.meaning
          (.unary .log (.rat .positive ⟨1 - threshold.val, belowOne⟩) :
            Val (.bool :: context) (.real .all))
          (Safe.unary .log (Safe.literal _ _)) (false, encode x)) = _
      rw [Safe.Values.unary_apply _ _ _ (Safe.literal _ _), Safe.Rules.literal_apply]
      have chosen : base.classify .aboveMinusOne (base.neg pRef.val) =
          .inr ⟨Dedekind.neg pRef.val,
            (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff pRef.val).mpr gapVal⟩ :=
        Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .aboveMinusOne)
          ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff pRef.val).mpr gapVal)
      rw [chosen]
      dsimp only
      rw [expLogRaw_inr, expPos_apply, expPos_apply]
      change ENNReal.ofReal (exp (logIntegral (Dedekind.selection.ofRat (1 - threshold.val)))) =
        ENNReal.ofReal (exp (logIntegral (Dedekind.add (Dedekind.selection.ofRat 1)
          (Dedekind.neg (Dedekind.selection.ofRat threshold.val)))))
      rw [Dedekind.ofRat_sub, Dedekind.sub_eq_add_neg]

end ExponentialAndBernoulli

section Categorical

/-- Extended log-density value (`Unit ⊕ ℝ`) for `Categorical.Code.code count`
in closed context `[.tensor [count] (.real .nonneg)]`: computes
`log (lw[lane]) - log (sum lw)` directly in `ℝ` where `lw[lane] > 0`, and
`inl ()` where `lw[lane] = 0` (with uniform fallback `-log count` at zero total). -/
@[trust_claim] def categoricalLogDensityVal (count : Nat) [NeZero count] :
    Val [.index [count], .tensor [count] (.real .nonneg)] (.sum .unit (.real .all)) :=
  let effective : [ℝ≥0^[count]] ⊢ ℝ≥0^[count] :=
    ch% weights ⊢ Density.Densities.Categorical.laneWeightsValue count weights
  let lanes := effective.weaken (.index [count])
  ch% choice ⊢
    match toPositive? (toReal (sum lanes)) with
    | none => none
    | some total =>
      match toPositive? (toReal lanes[choice]) with
      | none => none
      | some weight => some (log weight - log total)

/-- Closed extended log-density answer for `Categorical.Code.code count (.var .head)`
against finite-index counting measure `indexCountingLaw [count]`. -/
@[trust_claim] noncomputable def categoricalBaseLogAt (count : Nat) [NeZero count] :
    Core.Law.LawAnswer
      (logDensityAt (Hom.identity (environment [.tensor [count] (.real .nonneg)]))
        (.index [count]) (fun _ => indexCountingLaw [count]))
      (RePPL.Distributions.Categorical.Code.code count (.var .head)) := by
  let env : FirstOrderContext [.tensor [count] (.real .nonneg)] :=
    ⟨.tensor [count] (.real .nonneg), True.intro⟩
  let weightsEv : Meaning.Measurable.ValueEvidence env (.tensor [count] (.real .nonneg))
      (.var .head) :=
    ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable env (.tensor [count] (.real .nonneg)) _ rfl⟩
  let reading : Safe.FirstOrder.FirstOrderInterpretation env (.index [count])
      (RePPL.Distributions.Categorical.Code.code count (.var .head)) :=
    RePPL.Distributions.Categorical.Call.callInterpretation count weightsEv
  let cert := Density.Densities.Categorical.categoricalStockCertificate count weightsEv reading
    (Exact.Encoded.Encoding.closed env).encode (Exact.Encoded.Encoding.closed env).measurable
  let realizer := Density.Densities.Categorical.categoricalValueRealizer count (evidence := weightsEv)
    (encode := (Exact.Encoded.Encoding.closed env).encode)
  let churchAns : Exact.Encoded.ChurchDensityAnswer env.space env (.index [count]) .prob
      (RePPL.Distributions.Categorical.Code.code count (.var .head))
      (Kernel.const env.space (Density.Densities.Categorical.laneStock count))
      (Exact.Encoded.Encoding.closed env) :=
    ⟨realizer.exhibit, Exact.Plan.law_view_of reading
      ⟨cert.density, ⟨cert.density_measurable, cert.reconstruct⟩, realizer.realization⟩⟩
  let baseDens : Core.Law.LawAnswer
      (densityAt (Hom.identity (environment [.tensor [count] (.real .nonneg)]))
        (.index [count]) (fun _ => indexCountingLaw [count]))
      (RePPL.Distributions.Categorical.Code.code count (.var .head)) :=
    Density.Distributions.Law.ofClosedFirstOrder (env := env) (result := .index [count])
      (Ch.Carrier.Stock.Discrete.discrete (Ch.Syntax.Countable.Enumeration.shapeIndex [count])).finite
      churchAns
  have logPure : Core.Pure (categoricalLogDensityVal count) := by
    have readPure := (Density.Densities.Categorical.laneWeightsEvidence count weightsEv).pure
    unfold Core.Pure at readPure
    simp [categoricalLogDensityVal, Core.Pure, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, readPure, total_reads]
  let logExh : LogScalar [.index [count], .tensor [count] (.real .nonneg)] :=
    ⟨categoricalLogDensityVal count, logPure⟩
  refine logOfDensityAt baseDens logExh fun params lane => ?_
  obtain ⟨weightsCarried, ⟨⟩⟩ := params
  let weightsRaw : (Ty.tensor [count] (.real .nonneg)).denote base :=
    Space.Comparison.toAtomic (.tensor [count] (.real .nonneg)) weightsCarried
  let fullEnv := FirstOrderContext.cons (.index [count]) env
  have rawEq : (lane, (Hom.identity (environment [.tensor [count] (.real .nonneg)]))
      (weightsCarried, ())) = ofAtomicEnvironmentHom fullEnv (lane, weightsRaw, ()) := by
    change (lane, weightsCarried, ()) =
      (Space.Comparison.ofAtomic (.index [count]) lane,
        Space.Comparison.ofAtomic (.tensor [count] (.real .nonneg)) weightsRaw, ())
    rw [Space.Comparison.ofAtomic_toAtomic (.tensor [count] (.real .nonneg)) weightsCarried]
    rfl
  rw [rawEq, expLog_eq_raw,
    logScalar_eval_ofAtomic fullEnv logExh (lane, weightsRaw, ()),
    Exact.Law.Continuous.Law.Scalar.eval_ofAtomic fullEnv baseDens.exhibit (lane, weightsRaw, ())]
  have shareEv := Density.Densities.Categorical.laneShare_eval count weightsEv lane (weightsRaw, ())
  simp only [phrase_eval, Var.get] at shareEv
  have rhsEq : ENNReal.finite (baseDens.exhibit.value.eval base baseDens.exhibit.executable
      (lane, weightsRaw, ())) =
      RePPL.Distributions.Categorical.Law.laneMass count weightsRaw lane := shareEv
  rw [rhsEq]
  let lw := RePPL.Distributions.Categorical.Law.laneWeights count weightsRaw
  have totalPos : Dedekind.lt Dedekind.zero (Ch.Carrier.Lanes.laneTotal count lw).toReal := by
    rw [← NNReal.toReal_zero]
    exact (NNReal.zero_lt_iff_ne_zero _).mpr
      (RePPL.Distributions.Categorical.Law.laneWeights_total count weightsRaw)
  let baseWeightsVal : Val [.tensor [count] (.real .nonneg)] (.tensor [count] (.real .nonneg)) :=
    .var .head
  have lwRead : ∀ pure,
      ((Density.Densities.Categorical.laneWeightsValue count baseWeightsVal).weaken
          (.index [count])).eval base pure (lane, weightsRaw, ()) = lw := by
    intro pure
    unfold Phrase.weaken
    rw [Phrase.eval_rename]
    have step := Density.Densities.Categorical.laneWeightsValue_eval count weightsEv (weightsRaw, ())
    simpa [JDen.comap, Renaming.eval_weaken, phrase_eval, Var.get] using step
  have lwReadPos : ∀ (tot : base.Refined .positive) pure,
      (((Density.Densities.Categorical.laneWeightsValue count baseWeightsVal).weaken
          (.index [count])).weaken (.real .positive)).eval base pure (tot, lane, weightsRaw, ()) = lw := by
    intro tot pure
    unfold Phrase.weaken
    rw [Phrase.eval_rename]
    simpa [Phrase.weaken, JDen.comap, Renaming.eval_weaken] using lwRead _
  change expLogRaw ((categoricalLogDensityVal count).eval base logPure (lane, weightsRaw, ())) = _
  simp only [categoricalLogDensityVal, phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  rw [lwRead, RePPL.Distributions.Categorical.Law.reduce_laneTotal]
  have totChosen : base.classify .positive (Ch.Carrier.Lanes.laneTotal count lw).val =
      .inr ⟨(Ch.Carrier.Lanes.laneTotal count lw).toReal, totalPos⟩ :=
    Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) totalPos
  rw [totChosen]
  dsimp only
  rw [lwReadPos]
  by_cases wPos : Dedekind.lt Dedekind.zero (lw lane).val
  · have wChosen : base.classify .positive (lw lane).val = .inr ⟨(lw lane).val, wPos⟩ :=
      Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) wPos
    rw [wChosen]
    dsimp only
    rw [expLogRaw_inr, expPos_apply]
    change ENNReal.ofReal (exp (Dedekind.sub (logIntegral (lw lane).toReal)
        (logIntegral (Ch.Carrier.Lanes.laneTotal count lw).toReal))) =
      ENNReal.finite (NNReal.div (lw lane) (Ch.Carrier.Lanes.laneTotal count lw))
    rw [Dedekind.sub_eq_add_neg, exp_add, exp_neg,
      exp_log (lw lane).toReal wPos,
      exp_log (Ch.Carrier.Lanes.laneTotal count lw).toReal totalPos,
      ← Dedekind.div_eq_mul_inverse]
    have divEq : NNReal.toReal
        (NNReal.div (lw lane) (Ch.Carrier.Lanes.laneTotal count lw)) =
        Dedekind.div (lw lane).toReal (Ch.Carrier.Lanes.laneTotal count lw).toReal :=
      NNReal.toReal_div _ _
    rw [← divEq]
    exact ENNReal.ofReal_of_nonnegative
      (NNReal.div (lw lane) (Ch.Carrier.Lanes.laneTotal count lw)).property
  · have wChosen : base.classify .positive (lw lane).val = .inl () :=
      Ch.Carrier.Base.classify_of_not_holds (holds := Domain.Holds .positive) wPos
    have wZero : lw lane = NNReal.zero := NNReal.ext (by
      change (lw lane).val = Dedekind.zero
      have hge : Dedekind.le Dedekind.zero (lw lane).val := (lw lane).property
      real_grind)
    rw [wChosen]
    dsimp only
    rw [expLogRaw_inl]
    change ENNReal.zero =
      ENNReal.finite (NNReal.div (lw lane) (Ch.Carrier.Lanes.laneTotal count lw))
    rw [wZero]
    have zeroDiv : NNReal.div NNReal.zero (Ch.Carrier.Lanes.laneTotal count lw) =
        NNReal.zero := by
      apply NNReal.ext
      rw [NNReal.toReal_div, NNReal.toReal_zero, Dedekind.zero_div]
    rw [zeroDiv]
    rfl

/-- Extended log-density answer for `Categorical.Code.code count weights` in
any (including higher-order) context against counting measure on `Fin [count]`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def categoricalLogDensityAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} (count : Nat) [NeZero count]
    {weights : Val context (.tensor [count] (.real .nonneg))}
    (weightsPure : Core.Pure weights := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.index [count]) (fun _ => indexCountingLaw [count]))
      (RePPL.Distributions.Categorical.Code.code count weights) := by
  let sub : Substitution [.tensor [count] (.real .nonneg)] context := fun {_} v =>
    match v with
    | .head => weights
    | .tail v => nomatch v
  have subPure : ∀ {t : Ty} (v : Var [.tensor [count] (.real .nonneg)] t), Core.Pure (sub v)
    | _, .head => weightsPure
    | _, .tail v => nomatch v
  have eqProg : (RePPL.Distributions.Categorical.Code.code count (.var .head)).subst sub =
      RePPL.Distributions.Categorical.Code.code count weights :=
    RePPL.Distributions.Categorical.Code.code_subst sub (.var .head)
  rw [← eqProg]
  exact substLogAt (encode := encode) (categoricalBaseLogAt count) sub subPure

end Categorical

section Uniform

/-- Uniform probability measure on `𝕀` equals the stock Lebesgue reference
`volume.comap (refinedInclusion .unitInterval)`. -/
@[trust_claim] theorem uniform01_eq_unitInterval_measure :
    uniform01 = volume.comap (Ch.Carrier.Stock.Real.refinedInclusion .unitInterval) := by
  apply Measure.ext
  intro region measurable
  rw [Measure.comap_apply volume (Ch.Carrier.Stock.Real.refinedInclusion .unitInterval) measurable]
  have imgMeas : borel.Measurable (Set.image unitInclusion region) := by
    have imgEq : Set.image unitInclusion region =
        Set.inter (Set.preimage Measure.Real.clamp01 region) unitSet := by
      apply Set.ext
      intro r
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, u.property⟩
        change region (Measure.Real.clamp01 u.val)
        have clampSelf : Measure.Real.clamp01 u.val = u :=
          Subtype.ext (Measure.Real.clamp01_of_mem u.property)
        rw [clampSelf]
        exact hu
      · rintro ⟨hmem, hunit⟩
        refine ⟨⟨r, hunit⟩, ?_, rfl⟩
        have clampSelf : Measure.Real.clamp01 r = ⟨r, hunit⟩ :=
          Subtype.ext (Measure.Real.clamp01_of_mem hunit)
        rw [← clampSelf]
        exact hmem
    rw [imgEq]
    exact borel.inter (Measure.Real.clamp01_measurable measurable)
      (Measure.Real.measurable_icc Dedekind.zero Dedekind.one)
  have imgSub : Set.inter (Set.image unitInclusion region) unitSet =
      Set.image unitInclusion region := by
    apply Set.ext
    intro r
    constructor
    · exact fun h => h.1
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, u.property⟩
  have preEq : Set.preimage unitInclusion (Set.image unitInclusion region) = region := by
    apply Set.ext
    intro u
    constructor
    · rintro ⟨v, hv, eq⟩
      have same : v = u := Subtype.ext eq
      exact same ▸ hv
    · intro hu
      exact ⟨u, hu, rfl⟩
  have mapEq := Measure.map_apply uniform01 unitInclusion unitInclusion_measurable imgMeas
  rw [uniform01_map_unitInclusion, preEq, Measure.Real.restrictedUnit,
    Measure.restrict_apply volume unitSet imgMeas, imgSub] at mapEq
  exact mapEq.symm

/-- Primitive `Uniform` draw on `𝕀` has strictly-positive constant log-density
`0 : ℝ` against `unitIntervalLaw` in any context. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def uniformUnitPositiveLogAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .unitInterval) (fun _ => unitIntervalLaw))
      (Uniform (context := context)) where
  exhibit := ⟨.rat .all ⟨0, rfl⟩, rfl⟩
  holds := by
    have safe : Safe (Uniform (context := context)) Set.univ := Safe.prim .uniform Safe.argsNil
    refine ⟨_, Hom.constant (Space.product (space (.real .unitInterval)) X) SFinite.weightSpace
        ENNReal.one,
      Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have sec : Density.Law.sectionWeight
          (Hom.constant (Space.product (space (.real .unitInterval)) X) SFinite.weightSpace
            ENNReal.one) x =
          Hom.constant (space (.real .unitInterval)) SFinite.weightSpace ENNReal.one :=
        Hom.ext fun _ => rfl
      rw [sec, SFinite.weight_one]
      apply lawMeasure_injective .sfin (.real .unitInterval)
      change lawMeasure .sfin (.real .unitInterval)
          (SFinite.ofProbability (Safe.Meaning.meaning (Uniform (context := context)) safe
            (encode x))) =
        lawMeasure .sfin (.real .unitInterval) unitIntervalLaw
      rw [lawMeasure_ofMeasure]
      change lawMeasure .sfin (.real .unitInterval)
          (Space.Monad.Laws.embed .prob (space (.real .unitInterval))
            (Safe.Meaning.meaning (.prim .uniform .argsNil) safe (encode x))) = _
      rw [lawMeasure_embed, Safe.Rules.prim_apply .uniform .argsNil safe Safe.argsNil (encode x)]
      change (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.real .unitInterval).standardBorel
          (QuasiBorel.Probability.map (Hom.identity _) Space.Primitive.uniformLaw)).val = _
      rw [QuasiBorel.Probability.map_id]
      change (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.real .unitInterval).standardBorel
          Space.Primitive.uniformLaw).val = _
      rw [Space.Primitive.uniformLaw_toGiry]
      exact uniform01_eq_unitInterval_measure
    · change expPos (Safe.Meaning.meaning (.rat .all ⟨0, rfl⟩ :
          Val (.real .unitInterval :: context) (.real .all))
          (Safe.of_pure rfl _) (value, encode x)) = ENNReal.one
      rw [Safe.Rules.literal_apply]
      change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = ENNReal.one
      rw [Dedekind.ofRat_zero]
      exact expPos_zero

/-- Primitive `Uniform` draw on `𝕀` has extended log-density `inr 0` against
`unitIntervalLaw`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def uniformUnitLogAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} :
    Core.Law.LawAnswer (logDensityAt encode (.real .unitInterval) (fun _ => unitIntervalLaw))
      (Uniform (context := context)) :=
  toLogDensity uniformUnitPositiveLogAt

/-- Pushforward of `uniform01` by the affine map `u ↦ a + (b - a) * u` for
`a < b` has Lebesgue density `(b - a)⁻¹` on `(a, b)` and `0` elsewhere. -/
@[trust_claim] theorem uniform01_map_affine_density (a b : Carrier)
    (ordered : Dedekind.lt a b) :
    let width := Dedekind.sub b a
    have widthPos : Dedekind.lt Dedekind.zero width := by
      change Dedekind.lt Dedekind.zero (Dedekind.sub b a)
      real_grind
    have widthNonneg : Dedekind.le Dedekind.zero width := by
      change Dedekind.le Dedekind.zero (Dedekind.sub b a)
      real_grind
    uniform01.map (fun u : Measure.Real.UnitInterval => Dedekind.add a (Dedekind.mul width u.val))
        (MeasurableMap.comp (affine_measurable a width widthNonneg) unitInclusion_measurable) =
      volume.withDensity
        (Measure.ennrealIndicator (Measure.Real.Ioo a b)
          (fun _ => ENNReal.ofReal (Dedekind.inverse width))) := by
  intro width widthPos widthNonneg
  let affine : Carrier → Carrier := fun t => Dedekind.add a (Dedekind.mul width t)
  have affMeas : MeasurableMap borel borel affine := affine_measurable a width widthNonneg
  have compEq : uniform01.map (fun u : Measure.Real.UnitInterval => affine u.val)
      (MeasurableMap.comp affMeas unitInclusion_measurable) =
      Measure.Real.restrictedUnit.map affine affMeas := by
    rw [← uniform01_map_unitInclusion, Measure.map_comp]
  rw [compEq]
  apply Measure.ext
  intro region regionMeas
  rw [Measure.map_apply _ _ affMeas regionMeas, Measure.Real.restrictedUnit,
    Measure.restrict_apply volume unitSet (affMeas regionMeas),
    Measure.withDensity_apply volume _ regionMeas,
    ← Measure.lintegral_indicator volume _ regionMeas]
  have preInter : Set.inter (Set.preimage affine region) unitSet =
      Set.preimage affine (Set.inter region (Measure.Real.Icc a b)) := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨hreg, h0, h1⟩
      refine ⟨hreg, ?_, ?_⟩
      · have hmul : Dedekind.le Dedekind.zero (Dedekind.mul (Dedekind.sub b a) t) :=
          Dedekind.mul_nonnegative widthNonneg h0
        change Dedekind.le a (Dedekind.add a (Dedekind.mul (Dedekind.sub b a) t))
        real_grind
      · have h1t : Dedekind.le Dedekind.zero (Dedekind.sub Dedekind.one t) := by real_grind
        have hmul : Dedekind.le Dedekind.zero
            (Dedekind.mul (Dedekind.sub b a) (Dedekind.sub Dedekind.one t)) :=
          Dedekind.mul_nonnegative widthNonneg h1t
        have eq : Dedekind.mul (Dedekind.sub b a) (Dedekind.sub Dedekind.one t) =
            Dedekind.sub (Dedekind.sub b a) (Dedekind.mul (Dedekind.sub b a) t) := by
          real_grind
        rw [eq] at hmul
        change Dedekind.le (Dedekind.add a (Dedekind.mul (Dedekind.sub b a) t)) b
        real_grind
    · rintro ⟨hreg, ha, hb⟩
      change Dedekind.le a (Dedekind.add a (Dedekind.mul (Dedekind.sub b a) t)) at ha
      change Dedekind.le (Dedekind.add a (Dedekind.mul (Dedekind.sub b a) t)) b at hb
      refine ⟨hreg, ?_, ?_⟩
      · exact Classical.byContradiction fun hneg => by
          have tneg : Dedekind.lt Dedekind.zero (Dedekind.neg t) := by real_grind
          have hmul : Dedekind.lt Dedekind.zero
              (Dedekind.mul (Dedekind.sub b a) (Dedekind.neg t)) :=
            Dedekind.mul_positive widthPos tneg
          have eq : Dedekind.mul (Dedekind.sub b a) (Dedekind.neg t) =
              Dedekind.neg (Dedekind.mul (Dedekind.sub b a) t) := by
            real_grind
          rw [eq] at hmul
          real_grind
      · exact Classical.byContradiction fun hgt => by
          have tpos : Dedekind.lt Dedekind.zero (Dedekind.sub t Dedekind.one) := by real_grind
          have hmul : Dedekind.lt Dedekind.zero
              (Dedekind.mul (Dedekind.sub b a) (Dedekind.sub t Dedekind.one)) :=
            Dedekind.mul_positive widthPos tpos
          have eq : Dedekind.mul (Dedekind.sub b a) (Dedekind.sub t Dedekind.one) =
              Dedekind.sub (Dedekind.mul (Dedekind.sub b a) t) (Dedekind.sub b a) := by
            real_grind
          rw [eq] at hmul
          real_grind
  have iccMeas : borel.Measurable (Set.inter region (Measure.Real.Icc a b)) :=
    borel.inter regionMeas (measurable_icc a b)
  rw [preInter, ← Measure.map_apply volume affine affMeas iccMeas,
    map_volume_affine a width widthPos, Measure.smul_apply_measurable _ _ iccMeas]
  have iccEqIoo : volume (Set.inter region (Measure.Real.Icc a b)) =
      volume (Set.inter region (Measure.Real.Ioo a b)) := by
    apply Measure.measure_eq_of_null_difference
    · have nullEnds : volume.NullSet (Set.union (Set.singleton a) (Set.singleton b)) := by
        change volume (Set.union (Set.singleton a) (Set.singleton b)) = ENNReal.zero
        exact ENNReal.eq_zero_of_le_zero (ENNReal.le_trans (volume.union_le _ _) (by
          rw [volume_singleton, volume_singleton, ENNReal.zero_add]
          exact ENNReal.le_refl ENNReal.zero))
      refine nullEnds.mono fun x hx => ?_
      rcases hx with ⟨⟨hreg, hle1, hle2⟩, notIn⟩
      have notIoo : ¬(Dedekind.lt a x ∧ Dedekind.lt x b) := fun h => notIn ⟨hreg, h⟩
      by_cases h1 : a = x
      · exact Or.inl h1.symm
      · have lt1 : Dedekind.lt a x := by real_grind
        have notLt2 : ¬Dedekind.lt x b := fun h2 => notIoo ⟨lt1, h2⟩
        have eq2 : x = b := by real_grind
        exact Or.inr eq2
    · apply volume.null_empty.mono
      intro x hx
      have h1 : Dedekind.le a x := by have := hx.1.2.1; real_grind
      have h2 : Dedekind.le x b := by have := hx.1.2.2; real_grind
      exact hx.2 ⟨hx.1.1, h1, h2⟩
  rw [iccEqIoo]
  have rhsInd : Measure.ennrealIndicator region
      (Measure.ennrealIndicator (Measure.Real.Ioo a b)
        (fun _ => ENNReal.ofReal (Dedekind.inverse width))) =
      Measure.ennrealIndicator (Set.inter region (Measure.Real.Ioo a b))
        (fun _ => ENNReal.ofReal (Dedekind.inverse width)) := by
    funext x
    classical
    by_cases h1 : region x
    · rw [Measure.ennrealIndicator_of_mem h1]
      by_cases h2 : Measure.Real.Ioo a b x
      · rw [Measure.ennrealIndicator_of_mem h2,
          Measure.ennrealIndicator_of_mem (region := Set.inter region (Measure.Real.Ioo a b)) ⟨h1, h2⟩]
      · rw [Measure.ennrealIndicator_of_not_mem h2,
          Measure.ennrealIndicator_of_not_mem (region := Set.inter region (Measure.Real.Ioo a b))
            fun h => h2 h.2]
    · rw [Measure.ennrealIndicator_of_not_mem h1,
        Measure.ennrealIndicator_of_not_mem (region := Set.inter region (Measure.Real.Ioo a b))
          fun h => h1 h.1]
  rw [rhsInd, Measure.lintegral_indicator volume _ (borel.inter regionMeas (measurable_ioo a b)),
    Measure.lintegral_const, Measure.restrict_apply_univ]

/-- Extended log-density value (`Unit ⊕ ℝ`) for interval `Prelude.Uniform.uniform a b`
on `[.real .all, .real .all]` (`[b, a]`): returns `inr (-log (b - a))` when
`a < x < b`, and `inl ()` otherwise. -/
@[trust_claim] def uniformIntervalLogDensityVal :
    Val [.real .all, .real .all, .real .all] (.sum .unit (.real .all)) :=
  ch% lower, upper, point ⊢
    if lower < point then
      if point < upper then
        match toPositive? (upper - lower) with
        | none => none
        | some width => some (-log width)
      else none
    else none

/-- Extended log-density answer for interval `Prelude.Uniform.uniform` at any
ordered encoding (`a < b` at every encoded parameter) against Lebesgue measure
on `ℝ` (`inr (-log (b - a))` on `(a, b)`, `inl ()` outside). -/
@[trust_claim] noncomputable def uniformIntervalLogAt {X : Core.Law.QSpace}
    {encode : Hom X (environment [.real .all, .real .all])}
    (ordered : ∀ x : X.Carrier, Dedekind.lt (encode x).2.1.val (encode x).1.val) :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Prelude.Uniform.uniform where
  exhibit := ⟨uniformIntervalLogDensityVal, by
    simp [uniformIntervalLogDensityVal, Core.Pure, Phrase.admitted, total_reads]⟩
  holds := by
    have bodyPure : Core.Pure (.binary (.add rfl) (.var (.tail (.tail .head)))
        (.binary (.mul rfl) (.binary .sub (.var (.tail .head)) (.var (.tail (.tail .head))))
          (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var .head))) :
        Val [.real .unitInterval, .real .all, .real .all] (.real .all)) := rfl
    have safe : Safe RePPL.Distributions.Prelude.Uniform.uniform Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.prim .uniform Safe.argsNil)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.of_pure bodyPure Set.univ)))
    have logPure : Core.Pure uniformIntervalLogDensityVal := by
      simp [uniformIntervalLogDensityVal, Core.Pure, Phrase.admitted, total_reads]
    let logExh : LogScalar [.real .all, .real .all, .real .all] :=
      ⟨uniformIntervalLogDensityVal, logPure⟩
    let weight : Hom (Space.product (space (.real .all)) X) SFinite.weightSpace :=
      Hom.comp expLog (Hom.comp logExh.eval (Space.productMap (Hom.identity (space (.real .all))) encode))
    refine ⟨_, weight, Core.Law.lawDenotation _ safe, fun param => ?_, fun _ _ => rfl⟩
    let bVal := (encode param).1
    let aVal := (encode param).2.1
    have ord : Dedekind.lt aVal.val bVal.val := ordered param
    let width := Dedekind.sub bVal.val aVal.val
    have widthPos : Dedekind.lt Dedekind.zero width := by
      change Dedekind.lt Dedekind.zero (Dedekind.sub bVal.val aVal.val)
      real_grind
    have widthNonneg : Dedekind.le Dedekind.zero width := by
      change Dedekind.le Dedekind.zero (Dedekind.sub bVal.val aVal.val)
      real_grind
    apply lawMeasure_injective .sfin (.real .all)
    have unifEnv : FirstOrderContext [.real .all, .real .all] :=
      ⟨.real .all, .real .all, True.intro⟩
    have encEq : encode param = ofAtomicEnvironmentHom unifEnv (bVal, aVal, ()) := by
      change encode param = ((encode param).1, (encode param).2.1, ())
      rcases encode param with ⟨b', a', ⟨⟩⟩
      rfl
    let reading : Safe.FirstOrder.FirstOrderInterpretation unifEnv (.real .all)
        RePPL.Distributions.Prelude.Uniform.uniform := ⟨safe⟩
    have evalFun : (fun point : Measure.Real.UnitInterval =>
          Phrase.eval base
            (.binary (.add rfl) (.var (.tail (.tail .head)))
              (.binary (.mul rfl) (.binary .sub (.var (.tail .head)) (.var (.tail (.tail .head))))
                (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var .head))))
            bodyPure (point, bVal, aVal, ())) =
        (fun u : Measure.Real.UnitInterval =>
          Ch.Carrier.Stock.Real.realLift (Dedekind.add aVal.val (Dedekind.mul width u.val))) := by
      funext u
      simp only [phrase_eval, BinaryOp.eval, UnaryOp.eval, Var.get]
      rfl
    have lhsEq : lawMeasure .sfin (.real .all)
        (Space.Monad.Laws.embed .prob (space (.real .all))
          (Safe.Meaning.meaning RePPL.Distributions.Prelude.Uniform.uniform safe (encode param))) =
        (uniform01.map (fun u : Measure.Real.UnitInterval =>
          Dedekind.add aVal.val (Dedekind.mul width u.val))
          (MeasurableMap.comp (affine_measurable aVal.val width widthNonneg)
            unitInclusion_measurable)).map Ch.Carrier.Stock.Real.realLift
          Ch.Carrier.Stock.Real.realLift_measurable := by
      rw [lawMeasure_embed, encEq, ← Safe.FirstOrder.FirstOrderInterpretation.kernel_apply reading]
      have retInterp : Safe.FirstOrder.FirstOrderInterpretation
          (FirstOrderContext.cons (.real .unitInterval) unifEnv) (.real .all)
          (.ret (.binary (.add rfl) (.var (.tail (.tail .head)))
            (.binary (.mul rfl) (.binary .sub (.var (.tail .head)) (.var (.tail (.tail .head))))
              (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var .head))))) :=
        Safe.FirstOrder.FirstOrderInterpretation.ret bodyPure
      have unifInterp : Safe.FirstOrder.FirstOrderInterpretation unifEnv (.real .unitInterval)
          (Uniform (context := [.real .all, .real .all])) :=
        ⟨Safe.prim .uniform Safe.argsNil⟩
      have stepM : MeasurableMap (FirstOrder.real .unitInterval).space (FirstOrder.real .all).space
          (fun point : Measure.Real.UnitInterval =>
            Phrase.eval base
              (.binary (.add rfl) (.var (.tail (.tail .head)))
                (.binary (.mul rfl) (.binary .sub (.var (.tail .head)) (.var (.tail (.tail .head))))
                  (.unary (.widen (d := .unitInterval) (e := .all) rfl) (.var .head))))
              bodyPure (point, bVal, aVal, ())) := by
        rw [evalFun]
        exact MeasurableMap.comp Ch.Carrier.Stock.Real.realLift_measurable
          (MeasurableMap.comp (affine_measurable aVal.val width widthNonneg)
            unitInclusion_measurable)
      have step := Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
        bodyPure reading retInterp (bVal, aVal, ()) stepM
      refine step.trans ?_
      rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
      apply Measure.ext
      intro region regionMeas
      rw [Measure.map_apply _ _ _ regionMeas,
        Measure.map_apply _ _ _ regionMeas,
        Measure.map_apply _ _ _ (Ch.Carrier.Stock.Real.realLift_measurable regionMeas)]
      apply congrArg uniform01.toOuterMeasure.measure
      apply Set.ext
      intro u
      exact Iff.of_eq (congrArg region (congrFun evalFun u))
    change lawMeasure .sfin (.real .all)
        (Space.Monad.Laws.embed .prob (space (.real .all))
          (Safe.Meaning.meaning RePPL.Distributions.Prelude.Uniform.uniform safe (encode param))) =
      lawMeasure .sfin (.real .all)
        (SFinite.weight (Density.Law.sectionWeight weight param) lebesgueLaw)
    rw [lhsEq, uniform01_map_affine_density aVal.val bVal.val ord]
    have rhsEq : lawMeasure .sfin (.real .all)
        (SFinite.weight (Density.Law.sectionWeight weight param) lebesgueLaw) =
        Ch.Carrier.Stock.Real.real.measure.withDensity
          (fun x : base.Refined .all => weight (x, param)) := by
      have lawL : lebesgueLaw.val.map (Space.Comparison.toAtomic (.real .all))
          (toAtomic_measurable (.real .all)) = Ch.Carrier.Stock.Real.real.measure := by
        have h : lawMeasure .sfin (.real .all) lebesgueLaw = Ch.Carrier.Stock.Real.real.measure :=
          lawMeasure_ofMeasure (.real .all) Ch.Carrier.Stock.Real.real.measure
            Ch.Carrier.Stock.Real.real.finite
        rw [lawMeasure_eq] at h
        exact h
      have densMeas : ENNRealMeasurable (FirstOrder.real .all).space
          (fun x : base.Refined .all => weight (x, param)) :=
        (SFinite.weight_measurable (Density.Law.sectionWeight weight param)).comp
          (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable (.real .all))
      rw [lawMeasure_eq]
      change (SFinite.weight (Density.Law.sectionWeight weight param) lebesgueLaw).val.map
          (Space.Comparison.toAtomic (.real .all)) (toAtomic_measurable (.real .all)) = _
      rw [SFinite.weight_val]
      exact (Measure.map_withDensity lebesgueLaw.val (Space.Comparison.toAtomic (.real .all))
          (toAtomic_measurable (.real .all)) densMeas).trans
        (congrArg (fun m => m.withDensity (fun x : base.Refined .all => weight (x, param))) lawL)
    rw [rhsEq]
    have liftDens : (volume.withDensity (Measure.ennrealIndicator (Measure.Real.Ioo aVal.val bVal.val)
          (fun _ => ENNReal.ofReal (Dedekind.inverse width)))).map Ch.Carrier.Stock.Real.realLift
          Ch.Carrier.Stock.Real.realLift_measurable =
        Ch.Carrier.Stock.Real.real.measure.withDensity
          (fun x : base.Refined .all =>
            Measure.ennrealIndicator (Measure.Real.Ioo aVal.val bVal.val)
              (fun _ => ENNReal.ofReal (Dedekind.inverse width)) x.val) := by
      change (volume.withDensity _).map Ch.Carrier.Stock.Real.realEquivalence.inverse
          Ch.Carrier.Stock.Real.realEquivalence.inverse_measurable = _
      rw [← Measure.comap_equivalence,
        Density.Distributions.Gamma.comap_withDensity volume _
          (ENNRealMeasurable.indicator (measurable_ioo aVal.val bVal.val)
            (ENNRealMeasurable.constant borel _))]
      rfl
    rw [liftDens]
    apply congrArg Ch.Carrier.Stock.Real.real.measure.withDensity
    funext x
    let fullEnv := FirstOrderContext.cons (.real .all) unifEnv
    have rawPt : (x, encode param) = ofAtomicEnvironmentHom fullEnv (x, bVal, aVal, ()) := by
      rw [encEq]
      rfl
    change Measure.ennrealIndicator (Measure.Real.Ioo aVal.val bVal.val)
        (fun _ => ENNReal.ofReal (Dedekind.inverse width)) x.val =
      expLog (logExh.eval (x, encode param))
    rw [rawPt, expLog_eq_raw, logScalar_eval_ofAtomic fullEnv logExh (x, bVal, aVal, ())]
    change Measure.ennrealIndicator (Measure.Real.Ioo aVal.val bVal.val)
        (fun _ => ENNReal.ofReal (Dedekind.inverse width)) x.val =
      expLogRaw (uniformIntervalLogDensityVal.eval base logPure (x, bVal, aVal, ()))
    simp only [uniformIntervalLogDensityVal, phrase_eval, BinaryOp.eval, UnaryOp.eval,
      Var.get]
    by_cases h1 : Dedekind.lt aVal.val x.val
    · have t1 : base.lt aVal.val x.val = true := by
        show Measure.boolIndicator (fun pt => Dedekind.lt pt x.val) aVal.val = true
        simp only [Measure.boolIndicator, decide_eq_true_eq]
        exact h1
      rw [t1]
      dsimp only
      by_cases h2 : Dedekind.lt x.val bVal.val
      · have t2 : base.lt x.val bVal.val = true := by
          show Measure.boolIndicator (fun pt => Dedekind.lt pt bVal.val) x.val = true
          simp only [Measure.boolIndicator, decide_eq_true_eq]
          exact h2
        rw [t2]
        dsimp only
        have chosen : base.classify .positive (base.sub bVal.val aVal.val) = .inr ⟨width, widthPos⟩ :=
          Ch.Carrier.Base.classify_of_holds (holds := Domain.Holds .positive) widthPos
        rw [chosen]
        dsimp only
        rw [expLogRaw_inr, expPos_apply]
        change Measure.ennrealIndicator (Measure.Real.Ioo aVal.val bVal.val)
            (fun _ => ENNReal.ofReal (Dedekind.inverse width)) x.val =
          ENNReal.ofReal (exp (Dedekind.neg (logIntegral width)))
        rw [exp_neg, exp_log width widthPos,
          Measure.ennrealIndicator_of_mem (region := Measure.Real.Ioo aVal.val bVal.val) ⟨h1, h2⟩]
      · have t2 : base.lt x.val bVal.val = false := by
          show Measure.boolIndicator (fun pt => Dedekind.lt pt bVal.val) x.val = false
          simp only [Measure.boolIndicator, decide_eq_false_iff_not]
          exact h2
        rw [t2]
        dsimp only
        rw [expLogRaw_inl,
          Measure.ennrealIndicator_of_not_mem (region := Measure.Real.Ioo aVal.val bVal.val)
            fun h => h2 h.2]
    · have t1 : base.lt aVal.val x.val = false := by
        show Measure.boolIndicator (fun pt => Dedekind.lt pt x.val) aVal.val = false
        simp only [Measure.boolIndicator, decide_eq_false_iff_not]
        exact h1
      rw [t1]
      dsimp only
      rw [expLogRaw_inl,
        Measure.ennrealIndicator_of_not_mem (region := Measure.Real.Ioo aVal.val bVal.val)
          fun h => h1 h.1]

/-- Extended log-density answer for any substituted call `uniform a b` in any
context where `a < b` at every encoded parameter. -/
@[trust_claim] noncomputable def uniformSubstLogDensityAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)}
    {sub : Substitution [.real .all, .real .all] context}
    (upperPure : Core.Pure (sub Var.head) := by rfl)
    (lowerPure : Core.Pure (sub (Var.tail Var.head)) := by rfl)
    (ordered : ∀ x : X.Carrier,
      Dedekind.lt
        (Safe.Meaning.meaning (sub (Var.tail Var.head)) (Safe.of_pure lowerPure Set.univ)
          (encode x)).val
        (Safe.Meaning.meaning (sub Var.head) (Safe.of_pure upperPure Set.univ)
          (encode x)).val) :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Prelude.Uniform.uniform.subst sub) :=
  let subSafe : ∀ {t : Ty} (v : Var [.real .all, .real .all] t), Safe (sub v) Set.univ
    | _, .head => Safe.of_pure upperPure Set.univ
    | _, .tail .head => Safe.of_pure lowerPure Set.univ
    | _, .tail (.tail v) => nomatch v
  let subPure : ∀ {t : Ty} (v : Var [.real .all, .real .all] t), Core.Pure (sub v)
    | _, .head => upperPure
    | _, .tail .head => lowerPure
    | _, .tail (.tail v) => nomatch v
  let envHom : Hom (environment context) (environment [.real .all, .real .all]) :=
    Space.Traversal.assemble fun v => Safe.Meaning.meaning (sub v) (subSafe v)
  let along : Hom X (environment [.real .all, .real .all]) := Hom.comp envHom encode
  let alongOrdered : ∀ x : X.Carrier, Dedekind.lt (along x).2.1.val (along x).1.val := by
    intro x
    have hHead : (along x).1 =
        Safe.Meaning.meaning (sub Var.head) (Safe.of_pure upperPure Set.univ) (encode x) :=
      Space.Traversal.lookup_assemble (fun v => Safe.Meaning.meaning (sub v) (subSafe v))
        Var.head (encode x)
    have hTail : (along x).2.1 =
        Safe.Meaning.meaning (sub (Var.tail Var.head)) (Safe.of_pure lowerPure Set.univ)
          (encode x) :=
      Space.Traversal.lookup_assemble (fun v => Safe.Meaning.meaning (sub v) (subSafe v))
        (Var.tail Var.head) (encode x)
    rw [hHead, hTail]
    exact ordered x
  let baseAns := uniformIntervalLogAt (encode := along) alongOrdered
  let exh : LogScalar (.real .all :: context) :=
    ⟨baseAns.exhibit.value.subst (Substitution.lift sub),
      Phrase.admitted_subst _ (Density.Combinators.substLift_admitted subPure)
        baseAns.exhibit.executable⟩
  { exhibit := exh
    holds := by
      obtain ⟨baseSafe, baseDenotes⟩ :=
        (Core.Law.sem_churchLaw_iff _ baseAns.target).mp baseAns.denotation
      have progSubstSafe := Safe.subst RePPL.Distributions.Prelude.Uniform.uniform sub subSafe baseSafe
      refine ⟨_, baseAns.witness, Core.Law.lawDenotation _ progSubstSafe, fun x => ?_,
        fun x value => ?_⟩
      · have subEq : Safe.Meaning.meaning (RePPL.Distributions.Prelude.Uniform.uniform.subst sub)
            progSubstSafe (encode x) =
            Safe.Meaning.meaning RePPL.Distributions.Prelude.Uniform.uniform baseSafe (along x) :=
          Safe.Meaning.subst_at RePPL.Distributions.Prelude.Uniform.uniform baseSafe sub subSafe
            progSubstSafe (encode x) (along x) fun v =>
              (Space.Traversal.lookup_assemble (fun v => Safe.Meaning.meaning (sub v) (subSafe v))
                v (encode x)).symm
        have baseSat := baseAns.satisfaction x
        rw [baseDenotes] at baseSat
        change Space.Monad.Laws.embed .prob (space (.real .all))
            (Safe.Meaning.meaning (RePPL.Distributions.Prelude.Uniform.uniform.subst sub)
              progSubstSafe (encode x)) = _
        rw [subEq]
        exact baseSat
      · have valEq : exh.eval (value, encode x) = baseAns.exhibit.eval (value, along x) :=
          Safe.Meaning.subst_at baseAns.exhibit.value baseAns.exhibit.safe (Substitution.lift sub)
            (fun {_} v => match v with
              | .head => Safe.var _
              | .tail v => Safe.rename (sub v) (Renaming.weaken (.real .all)) (subSafe v))
            exh.safe (value, encode x) (value, along x) fun v => by
              cases v with
              | head =>
                  exact Safe.Values.var_apply (context := .real .all :: context) .head (Safe.var _)
                    (value, encode x)
              | tail v =>
                  change Safe.Meaning.meaning ((sub v).weaken (.real .all))
                      (Safe.rename (sub v) (Renaming.weaken (.real .all)) (subSafe v))
                      (value, encode x) = _
                  rw [Safe.Meaning.weaken (sub v) (subSafe v) _ value (encode x)]
                  exact (Space.Traversal.lookup_assemble
                    (fun v => Safe.Meaning.meaning (sub v) (subSafe v)) v (encode x)).symm
        exact (congrArg expLog valEq).trans (baseAns.realization x value) }

end Uniform

section RegisteredRules

variable {X : Core.Law.QSpace} {context : Ctx} {encode : Hom X (environment context)}

/-- Strictly-positive quadratic log-density rule for any call to `normal` in any
context against Lebesgue measure on `ℝ` (no `log(exp(...))`). -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def normalSubstPositiveLogDensityAt
    {sub : Substitution [.real .positive, .real .all] context}
    (scalePure : Core.Pure (sub Var.head) := by rfl)
    (meanPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Prelude.Normal.normal.subst sub) :=
  substPosAt normalBasePositiveLogAt sub fun {_} v => match v with
    | .head => scalePure
    | .tail .head => meanPure
    | .tail (.tail v) => nomatch v

/-- Extended log-density rule for any call to `normal` (embedded via `inr` from
the strictly-positive quadratic log-density). -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def normalSubstLogDensityAt
    {sub : Substitution [.real .positive, .real .all] context}
    (scalePure : Core.Pure (sub Var.head) := by rfl)
    (meanPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Prelude.Normal.normal.subst sub) :=
  toLogDensity (normalSubstPositiveLogDensityAt scalePure meanPure)

/-- Strictly-positive quadratic log-density rule for `normal` in its own context. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def normalPositiveLogDensityAt
    {encode : Hom X (environment [.real .positive, .real .all])} :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Prelude.Normal.normal :=
  posReindex encode (fun _ => rfl) normalBasePositiveLogAt

/-- Strictly-positive quadratic log-density rule for any call to `gaussian`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gaussianSubstPositiveLogDensityAt
    {sub : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context}
    (argPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst sub) :=
  substPosAt gaussianBasePositiveLogAt sub fun {_} v => match v with
    | .head => argPure
    | .tail v => nomatch v

/-- Extended log-density rule for any call to `gaussian`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gaussianSubstLogDensityAt
    {sub : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context}
    (argPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst sub) :=
  toLogDensity (gaussianSubstPositiveLogDensityAt argPure)

/-- Strictly-positive quadratic log-density rule for any call to `gaussianDirect`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gaussianDirectSubstPositiveLogDensityAt
    {sub : Substitution [RePPL.Distributions.Normal.Polar.Proposal.parameterType] context}
    (argPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Normal.Direct.Code.gaussianDirect.subst sub) :=
  substPosAt gaussianDirectBasePositiveLogAt sub fun {_} v => match v with
    | .head => argPure
    | .tail v => nomatch v

/-- Strictly-positive log-density rule for any call to `gamma` against Lebesgue
measure on `ℝ>0`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gammaSubstPositiveLogDensityAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (ratePure : Core.Pure (sub Var.head) := by rfl)
    (shapePure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (positiveLogDensityAt encode (.real .positive) (fun _ => positiveLaw))
      (RePPL.Distributions.Gamma.Code.gamma.subst sub) :=
  substPosAt gammaBasePositiveLogAt sub fun {_} v => match v with
    | .head => ratePure
    | .tail .head => shapePure
    | .tail (.tail v) => nomatch v

/-- Extended log-density rule for any call to `gamma`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gammaSubstLogDensityAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (ratePure : Core.Pure (sub Var.head) := by rfl)
    (shapePure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .positive) (fun _ => positiveLaw))
      (RePPL.Distributions.Gamma.Code.gamma.subst sub) :=
  toLogDensity (gammaSubstPositiveLogDensityAt ratePure shapePure)

/-- Extended log-density rule for any call to `gammaRatio` against Lebesgue
measure on `ℝ>0`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def gammaRatioSubstLogDensityAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (secondPure : Core.Pure (sub Var.head) := by rfl)
    (firstPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .positive) (fun _ => positiveLaw))
      (RePPL.Distributions.Beta.Code.gammaRatio.subst sub) :=
  substLogAt gammaRatioBaseLogAt sub fun {_} v => match v with
    | .head => secondPure
    | .tail .head => firstPure
    | .tail (.tail v) => nomatch v

/-- Extended log-density rule for any call to `beta` against Lebesgue measure on `𝕀`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def betaSubstLogDensityAt
    {sub : Substitution [.real .positive, .real .positive] context}
    (secondPure : Core.Pure (sub Var.head) := by rfl)
    (firstPure : Core.Pure (sub (Var.tail Var.head)) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .unitInterval) (fun _ => unitIntervalLaw))
      (RePPL.Distributions.Beta.Code.beta.subst sub) :=
  substLogAt betaBaseLogAt sub fun {_} v => match v with
    | .head => secondPure
    | .tail .head => firstPure
    | .tail (.tail v) => nomatch v

/-- Extended log-density rule for any call to `exponential` against Lebesgue
measure on `ℝ`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def exponentialSubstLogDensityAt
    {sub : Substitution [.real .positive] context}
    (ratePure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      (RePPL.Distributions.Exponential.Code.exponential.subst sub) :=
  substLogAt exponentialBaseLogAt sub fun {_} v => match v with
    | .head => ratePure
    | .tail v => nomatch v

/-- Extended log-density rule for `exponential` in its own context. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def exponentialLogDensityAt
    {encode : Hom X (environment [.real .positive])} :
    Core.Law.LawAnswer (logDensityAt encode (.real .all) (fun _ => lebesgueLaw))
      RePPL.Distributions.Exponential.Code.exponential :=
  logReindex encode (fun _ => rfl) exponentialBaseLogAt

/-- Extended log-density rule for any call to `bernoulli` against counting
measure on `𝔹`. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def bernoulliSubstLogDensityAt
    {sub : Substitution [.real .unitInterval] context}
    (probPure : Core.Pure (sub Var.head) := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode .bool (fun _ => boolLaw))
      (RePPL.Distributions.Prelude.Bernoulli.bernoulli.subst sub) :=
  substLogAt bernoulliBaseLogAt sub fun {_} v => match v with
    | .head => probPure
    | .tail v => nomatch v

/-- Extended log-density rule for `bernoulli` in its own context. -/
@[api rules, algorithm distributionLogDensityRank, macro_inline, trust_claim]
noncomputable def bernoulliLogDensityAt
    {encode : Hom X (environment [.real .unitInterval])} :
    Core.Law.LawAnswer (logDensityAt encode .bool (fun _ => boolLaw))
      RePPL.Distributions.Prelude.Bernoulli.bernoulli :=
  logReindex encode (fun _ => rfl) bernoulliBaseLogAt

end RegisteredRules

end RePPL.Inference.Density.Log.Distributions

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
