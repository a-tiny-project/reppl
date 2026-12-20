module

public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.Weighted.Estimators.Reciprocal
public import RePPL.Inference.Weighted.Estimators.Coverage
public import Probability.Analysis.Logarithm.Coordinate
public import Probability.Analysis.Gamma.Envelope
public import Probability.Measure.Integral.Real
public import Probability.Measure.Integral.Real.Nonnegative
public import Probability.Measure.AlmostEverywhere.Transport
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

namespace RePPL.Ch

open Syntax.Core Syntax.Type

/-- Church type `Unit ⊕ ℝ` representing an extended log-weight where `inl ()`
denotes zero weight (`-∞`) and `inr l` denotes `exp l > 0`. -/
abbrev LogWeightTy : Ty := ty% Option ℝ

/-- Pure conversion from a nonnegative real weight to `Unit ⊕ ℝ` via
classification at positivity followed by `log`: zero maps to `inl ()` and
positive `w` maps to `inr (log w)`. -/
def Syntax.Core.Code.logOfNonneg {context : Ctx} (weight : Val context (.real .nonneg)) :
    Val context LogWeightTy :=
  ch% match toPositive? (toReal weight) with
    | none => none
    | some w => some (log w)

/-- Pure conversion from a nonnegative real weight to negated log-domain
`Unit ⊕ ℝ`: zero maps to `inl ()` (`+∞`) and positive `w` maps to
`inr (-log w)`. -/
def Syntax.Core.Code.negLogOfNonneg {context : Ctx} (weight : Val context (.real .nonneg)) :
    Val context LogWeightTy :=
  ch% match toPositive? (toReal weight) with
    | none => none
    | some w => some (-log w)

/-- Negate a `Unit ⊕ ℝ` log-weight in place, preserving the `inl ()` zero
sentinel. -/
def Syntax.Core.Code.negateLog {context : Ctx} (value : Val context LogWeightTy) :
    Val context LogWeightTy :=
  ch% match value with
    | none => none
    | some x => some (-x)

/-- Exponentiate a `Unit ⊕ ℝ` log-weight back to `ℝ≥0`, decoding `inl ()` as
`0` and `inr l` as `exp l`. -/
def Syntax.Core.Code.expOfLog {context : Ctx} (value : Val context LogWeightTy) :
    Val context (.real .nonneg) :=
  ch% match value with
    | none => 0
    | some x => toNNReal (exp x : ℝ>0)

/-- Evaluate a nonnegative stochastic density estimator in `Unit ⊕ ℝ` log space. -/
def Syntax.Core.Code.logEstimate {context : Ctx} {ty : Ty}
    (estimator : Code (ty :: context) .prob (.real .nonneg)) :
    Code (ty :: context) .prob LogWeightTy :=
  ch% do
    let weight ← estimator
    return Code.logOfNonneg weight

/-- Evaluate `-log` of a nonnegative stochastic density estimator in `Unit ⊕ ℝ`. -/
def Syntax.Core.Code.negLogEstimate {context : Ctx} {ty : Ty}
    (estimator : Code (ty :: context) .prob (.real .nonneg)) :
    Code (ty :: context) .prob LogWeightTy :=
  ch% do
    let weight ← estimator
    return Code.negLogOfNonneg weight

/-- Convert a `Unit ⊕ ℝ` log-density estimator back to a nonnegative density
estimator via `exp`. -/
def Syntax.Core.Code.expEstimate {context : Ctx} {ty : Ty}
    (estimator : Code (ty :: context) .prob LogWeightTy) :
    Code (ty :: context) .prob (.real .nonneg) :=
  ch% do
    let weight ← estimator
    return Code.expOfLog weight

/-- Draw from a reciprocal sampler and encode its weight in `Unit ⊕ ℝ` log space. -/
def Syntax.Core.Code.logReciprocal {context : Ctx} {ty : Ty}
    (sampler : Code context .prob (.product ty (.real .nonneg))) :
    Code context .prob (.product ty LogWeightTy) :=
  ch% do
    let sample ← sampler
    return (sample.1, Code.logOfNonneg sample.2)

/-- Draw from a reciprocal sampler and encode `-log` of its weight in `Unit ⊕ ℝ`. -/
def Syntax.Core.Code.negLogReciprocal {context : Ctx} {ty : Ty}
    (sampler : Code context .prob (.product ty (.real .nonneg))) :
    Code context .prob (.product ty LogWeightTy) :=
  ch% do
    let sample ← sampler
    return (sample.1, Code.negLogOfNonneg sample.2)

/-- Convert a log-domain reciprocal sampler back to a nonnegative weighted
sampler via `exp`. -/
def Syntax.Core.Code.expReciprocal {context : Ctx} {ty : Ty}
    (sampler : Code context .prob (.product ty LogWeightTy)) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ch% do
    let sample ← sampler
    return (sample.1, Code.expOfLog sample.2)

@[trust_claim] theorem Syntax.Core.Code.logOfNonneg_pure {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightPure : Pure weight) :
    Pure (Code.logOfNonneg weight) := by
  change Phrase.admitted _ = true
  simp [Code.logOfNonneg, Phrase.admitted, Ty.total, weightPure]

@[trust_claim] theorem Syntax.Core.Code.negLogOfNonneg_pure {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightPure : Pure weight) :
    Pure (Code.negLogOfNonneg weight) := by
  change Phrase.admitted _ = true
  simp [Code.negLogOfNonneg, Phrase.admitted, Ty.total, weightPure]

@[trust_claim] theorem Syntax.Core.Code.negateLog_pure {context : Ctx}
    {value : Val context LogWeightTy} (valuePure : Pure value) :
    Pure (Code.negateLog value) := by
  change Phrase.admitted _ = true
  simp [Code.negateLog, Phrase.admitted, Ty.total, valuePure]

@[trust_claim] theorem Syntax.Core.Code.expOfLog_pure {context : Ctx}
    {value : Val context LogWeightTy} (valuePure : Pure value) :
    Pure (Code.expOfLog value) := by
  change Phrase.admitted _ = true
  simp [Code.expOfLog, Phrase.admitted, Ty.total, valuePure]

@[trust_claim] theorem Syntax.Core.Code.logOfNonneg_safe {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ) :
    Meaning.Safe (Code.logOfNonneg weight) Probability.Measure.Set.univ :=
  Meaning.Safe.valueSumCases
    (Meaning.Safe.unary _ (Meaning.Safe.unary _ weightSafe))
    (Meaning.Safe.inl Meaning.Safe.unit)
    (Meaning.Safe.inr (Meaning.Safe.unary _ (Meaning.Safe.var .head)))

@[trust_claim] theorem Syntax.Core.Code.negLogOfNonneg_safe {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ) :
    Meaning.Safe (Code.negLogOfNonneg weight) Probability.Measure.Set.univ :=
  Meaning.Safe.valueSumCases
    (Meaning.Safe.unary _ (Meaning.Safe.unary _ weightSafe))
    (Meaning.Safe.inl Meaning.Safe.unit)
    (Meaning.Safe.inr (Meaning.Safe.unary _ (Meaning.Safe.unary _ (Meaning.Safe.var .head))))

@[trust_claim] theorem Syntax.Core.Code.negateLog_safe {context : Ctx}
    {value : Val context LogWeightTy} (valueSafe : Meaning.Safe value Probability.Measure.Set.univ) :
    Meaning.Safe (Code.negateLog value) Probability.Measure.Set.univ :=
  Meaning.Safe.valueSumCases valueSafe
    (Meaning.Safe.inl Meaning.Safe.unit)
    (Meaning.Safe.inr (Meaning.Safe.unary _ (Meaning.Safe.var .head)))

@[trust_claim] theorem Syntax.Core.Code.expOfLog_safe {context : Ctx}
    {value : Val context LogWeightTy} (valueSafe : Meaning.Safe value Probability.Measure.Set.univ) :
    Meaning.Safe (Code.expOfLog value) Probability.Measure.Set.univ :=
  Meaning.Safe.valueSumCases valueSafe
    (Meaning.Safe.literal _ _)
    (Meaning.Safe.unary _ (Meaning.Safe.unary _ (Meaning.Safe.var .head)))

end RePPL.Ch

namespace RePPL.Inference.Weighted.LogEstimate

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm
open Probability.Analysis.Gamma.Envelope
open Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Encoded
open RePPL.Inference.Weighted.Estimate
open RePPL.Inference.Weighted.Estimators.Reciprocal
open RePPL.Inference.Weighted.Estimators.Coverage

abbrev logWeightFirstOrder : FirstOrder LogWeightTy := .sum .unit (.real .all)

/-- Encode a nonnegative weight as a Church `Unit ⊕ ℝ` value: `0 ↦ inl ()` and
`w > 0 ↦ inr (log w)`. -/
noncomputable def encodeLog (weight : NNReal) : LogWeightTy.denote base :=
  Sum.map id (fun value => ⟨value, trivial⟩) (Logarithm.encode weight)

/-- Decode a Church `Unit ⊕ ℝ` log-weight back to `NNReal`: `inl () ↦ 0` and
`inr l ↦ exp l`. -/
noncomputable def decodeLog (value : LogWeightTy.denote base) : NNReal :=
  Logarithm.decode (Sum.map id Subtype.val value)

/-- Negate a Church `Unit ⊕ ℝ` log-weight while preserving `inl ()`. -/
noncomputable def negateLogValue : LogWeightTy.denote base → LogWeightTy.denote base
  | .inl () => .inl ()
  | .inr l => .inr ⟨neg l.val, trivial⟩

/-- Read the real payload of a Church `Unit ⊕ ℝ` log-weight, defaulting to `0`
on `inl ()`. -/
noncomputable def realOfLog : LogWeightTy.denote base → Carrier
  | .inl () => zero
  | .inr l => l.val

@[trust_claim] theorem decodeLog_encodeLog (weight : NNReal) :
    decodeLog (encodeLog weight) = weight := by
  unfold decodeLog encodeLog
  refine (congrArg Logarithm.decode ?_).trans (Logarithm.decode_encode weight)
  cases Logarithm.encode weight with
  | inl u => cases u; rfl
  | inr l => rfl

@[trust_claim] theorem encodeLog_decodeLog (value : LogWeightTy.denote base) :
    encodeLog (decodeLog value) = value := by
  unfold decodeLog encodeLog
  rw [Logarithm.encode_decode, Sum.map_map]
  cases value with
  | inl u => cases u; rfl
  | inr l => rfl

@[trust_claim] theorem encodeLog_zero : encodeLog NNReal.zero = Sum.inl () := by
  unfold encodeLog
  rw [Logarithm.encode_zero]
  rfl

@[trust_claim] theorem encodeLog_of_pos {weight : NNReal} (positive : lt zero weight.toReal) :
    encodeLog weight = Sum.inr ⟨logIntegral weight.toReal, trivial⟩ := by
  unfold encodeLog Logarithm.encode
  rw [Positive.classify_of_positive weight.toReal positive]
  let p : Positive := ⟨weight.toReal, positive⟩
  change (Sum.inr ⟨Positive.log p, trivial⟩ : LogWeightTy.denote base) = _
  rw [Positive.log_eq]

@[trust_claim] theorem encodeLog_eq_inl_iff (weight : NNReal) :
    encodeLog weight = Sum.inl () ↔ weight = NNReal.zero := by
  constructor
  · intro equal
    have decoded := congrArg decodeLog equal
    rw [decodeLog_encodeLog] at decoded
    exact decoded.trans rfl
  · intro zeroWeight
    rw [zeroWeight]
    exact encodeLog_zero

@[trust_claim] theorem decodeLog_inl : decodeLog (Sum.inl ()) = NNReal.zero := rfl

@[trust_claim] theorem decodeLog_inr (l : base.Refined .all) :
    decodeLog (Sum.inr l) = NNReal.ofReal (exp l.val) := by
  apply NNReal.ext
  show (Positive.exp l.val).toNonnegative.toReal = (NNReal.ofReal (exp l.val)).toReal
  rw [Positive.toNonnegative_toReal, Positive.exp_val,
    NNReal.toReal_ofReal (exp_positive l.val).1]

@[trust_claim] theorem realOfLog_eq_log_decodeLog (value : LogWeightTy.denote base) :
    realOfLog value = logIntegral (decodeLog value).toReal := by
  cases value with
  | inl u =>
    cases u
    rw [realOfLog, decodeLog_inl, NNReal.toReal_zero, log_of_nonpositive zero (le_refl zero)]
  | inr l =>
    rw [realOfLog, decodeLog_inr, NNReal.toReal_ofReal (exp_positive l.val).1,
      Probability.Analysis.log_exp]

@[trust_claim] theorem realOfLog_encodeLog (weight : NNReal) :
    realOfLog (encodeLog weight) = logIntegral weight.toReal := by
  rcases NNReal.eq_zero_or_zero_lt weight with rfl | positive
  · rw [encodeLog_zero, realOfLog, NNReal.toReal_zero, log_of_nonpositive zero (le_refl zero)]
  · rw [encodeLog_of_pos positive, realOfLog]

@[trust_claim] theorem realOfLog_negate_encodeLog (weight : NNReal) :
    realOfLog (negateLogValue (encodeLog weight)) = neg (logIntegral weight.toReal) := by
  rcases NNReal.eq_zero_or_zero_lt weight with rfl | positive
  · rw [encodeLog_zero, negateLogValue, realOfLog, NNReal.toReal_zero,
      log_of_nonpositive zero (le_refl zero), neg_zero]
  · rw [encodeLog_of_pos positive, negateLogValue, realOfLog]

private theorem allToReal_measurable :
    MeasurableMap (realSpace .all) borel (fun x : base.Refined .all => x.val) :=
  Space.comap_map Subtype.val borel

private theorem realToAll_measurable :
    MeasurableMap borel (realSpace .all) (fun x : Carrier => (⟨x, trivial⟩ : base.Refined .all)) := by
  intro set measurable
  obtain ⟨baseSet, baseMeasurable, rfl⟩ :=
    (Space.comap_measurable_iff Subtype.val borel set).mp measurable
  exact baseMeasurable

@[trust_claim] theorem encodeLog_measurable :
    MeasurableMap nonnegativeBorel logWeightFirstOrder.space encodeLog := by
  have lifted : MeasurableMap coordinateBorel logWeightFirstOrder.space
      (Sum.map id fun value : Carrier => (⟨value, trivial⟩ : base.Refined .all)) :=
    MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) realToAll_measurable
  intro set measurable
  exact MeasurableMap.comp lifted Logarithm.encode_measurable measurable

@[trust_claim] theorem decodeLog_measurable :
    MeasurableMap logWeightFirstOrder.space nonnegativeBorel decodeLog := by
  have projected : MeasurableMap logWeightFirstOrder.space coordinateBorel
      (Sum.map id (Subtype.val : base.Refined .all → Carrier)) :=
    MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) allToReal_measurable
  intro set measurable
  exact MeasurableMap.comp Logarithm.decode_measurable projected measurable

@[trust_claim] theorem negateLogValue_measurable :
    MeasurableMap logWeightFirstOrder.space logWeightFirstOrder.space negateLogValue := by
  have negAll : MeasurableMap (realSpace .all) (realSpace .all)
      (fun l : base.Refined .all => (⟨neg l.val, trivial⟩ : base.Refined .all)) :=
    MeasurableMap.comp realToAll_measurable (MeasurableMap.comp neg_measurable allToReal_measurable)
  have same : negateLogValue = Sum.map id (fun l : base.Refined .all => ⟨neg l.val, trivial⟩) := by
    funext x
    cases x with
    | inl u => cases u; rfl
    | inr l => rfl
  rw [same]
  intro set measurable
  exact MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) negAll measurable

@[trust_claim] theorem realOfLog_measurable :
    MeasurableMap logWeightFirstOrder.space borel realOfLog := by
  have same : realOfLog = Sum.elim (fun _ => zero) (fun l : base.Refined .all => l.val) := by
    funext x
    cases x with
    | inl u => cases u; rfl
    | inr l => rfl
  rw [same]
  intro set measurable
  exact MeasurableMap.sum_elim (MeasurableMap.constant (Space.discrete Unit) borel zero)
    allToReal_measurable measurable

@[trust_claim] theorem logOfNonneg_eval {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightPure : Pure weight)
    (input : Env base context) :
    (Code.logOfNonneg weight).eval base (Code.logOfNonneg_pure weightPure) input =
      encodeLog (weight.eval base weightPure input) := by
  have hpure := Code.logOfNonneg_pure weightPure
  revert hpure
  unfold Code.logOfNonneg
  intro hpure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval]
  let w : NNReal := weight.eval base weightPure input
  by_cases pos : lt zero w.toReal
  · have classified : base.classify .positive w.val = .inr ⟨w.val, pos⟩ :=
      Ch.Carrier.Uniform.toPositive_of_positive pos
    dsimp only [w] at classified
    simp only [classified]
    exact (encodeLog_of_pos pos).symm
  · have classified : base.classify .positive w.val = .inl () :=
      Ch.Carrier.Uniform.toPositive_of_not_positive pos
    have zeroW : w = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt w with h0 | hpos
      · exact h0
      · exact absurd hpos pos
    dsimp only [w] at classified zeroW
    simp only [classified]
    rw [zeroW, encodeLog_zero]

@[trust_claim] theorem negLogOfNonneg_eval {context : Ctx}
    {weight : Val context (.real .nonneg)} (weightPure : Pure weight)
    (input : Env base context) :
    (Code.negLogOfNonneg weight).eval base (Code.negLogOfNonneg_pure weightPure) input =
      negateLogValue (encodeLog (weight.eval base weightPure input)) := by
  have hpure := Code.negLogOfNonneg_pure weightPure
  revert hpure
  unfold Code.negLogOfNonneg
  intro hpure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval]
  let w : NNReal := weight.eval base weightPure input
  by_cases pos : lt zero w.toReal
  · have classified : base.classify .positive w.val = .inr ⟨w.val, pos⟩ :=
      Ch.Carrier.Uniform.toPositive_of_positive pos
    dsimp only [w] at classified
    simp only [classified]
    rw [encodeLog_of_pos pos]
    rfl
  · have classified : base.classify .positive w.val = .inl () :=
      Ch.Carrier.Uniform.toPositive_of_not_positive pos
    have zeroW : w = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt w with h0 | hpos
      · exact h0
      · exact absurd hpos pos
    dsimp only [w] at classified zeroW
    simp only [classified]
    rw [zeroW, encodeLog_zero]
    rfl

@[trust_claim] theorem expOfLog_eval {context : Ctx}
    {value : Val context LogWeightTy} (valuePure : Pure value)
    (input : Env base context) :
    (Code.expOfLog value).eval base (Code.expOfLog_pure valuePure) input =
      decodeLog (value.eval base valuePure input) := by
  have hpure := Code.expOfLog_pure valuePure
  revert hpure
  unfold Code.expOfLog
  intro hpure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval]
  cases value.eval base valuePure input with
  | inl u =>
    cases u
    exact NNReal.ofRat_zero
  | inr l =>
    rw [decodeLog_inr]
    apply NNReal.ext
    exact (NNReal.toReal_ofReal (exp_positive l.val).1).symm

section FirstOrderLogCode

variable {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

@[trust_claim] theorem logEstimateFirstOrder
    {estimator : Code (ty :: context) .prob (.real .nonneg)}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimator) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) logWeightFirstOrder
      (Code.logEstimate estimator) :=
  estimatorMeaning.bind (FirstOrderInterpretation.ret (Code.logOfNonneg_pure rfl))

@[trust_claim] theorem logEstimate_delivers
    {estimator : Code (ty :: context) .prob (.real .nonneg)}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimator)
    (input : Env base (ty :: context)) :
    (logEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning).kernel
        input =
      (estimatorMeaning.kernel input).map encodeLog encodeLog_measurable := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      logWeightFirstOrder (.ret (Code.logOfNonneg (.var .head))) :=
    FirstOrderInterpretation.ret (Code.logOfNonneg_pure rfl)
  refine (FirstOrderInterpretation.kernel_bind_apply (.real .nonneg)
      (logEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (estimatorMeaning.kernel input))
      (Kernel.ext fun weight => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.logOfNonneg_pure rfl) retI
      (weight, input)).trans ?_
  rw [logOfNonneg_eval rfl]
  simp only [phrase_eval, Var.get]

@[trust_claim] theorem negLogEstimateFirstOrder
    {estimator : Code (ty :: context) .prob (.real .nonneg)}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimator) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) logWeightFirstOrder
      (Code.negLogEstimate estimator) :=
  estimatorMeaning.bind (FirstOrderInterpretation.ret (Code.negLogOfNonneg_pure rfl))

@[trust_claim] theorem negLogEstimate_delivers
    {estimator : Code (ty :: context) .prob (.real .nonneg)}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) estimator)
    (input : Env base (ty :: context)) :
    (negLogEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning).kernel
        input =
      (estimatorMeaning.kernel input).map (fun w => negateLogValue (encodeLog w))
        (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable) := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      logWeightFirstOrder (.ret (Code.negLogOfNonneg (.var .head))) :=
    FirstOrderInterpretation.ret (Code.negLogOfNonneg_pure rfl)
  refine (FirstOrderInterpretation.kernel_bind_apply (.real .nonneg)
      (negLogEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (estimatorMeaning.kernel input))
      (Kernel.ext fun weight => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.negLogOfNonneg_pure rfl) retI
      (weight, input)).trans ?_
  rw [negLogOfNonneg_eval rfl]
  simp only [phrase_eval, Var.get]

@[trust_claim] theorem expEstimateFirstOrder
    {estimator : Code (ty :: context) .prob LogWeightTy}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      logWeightFirstOrder estimator) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.expEstimate estimator) :=
  estimatorMeaning.bind (FirstOrderInterpretation.ret (Code.expOfLog_pure rfl))

@[trust_claim] theorem expEstimate_delivers
    {estimator : Code (ty :: context) .prob LogWeightTy}
    (estimatorMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      logWeightFirstOrder estimator)
    (input : Env base (ty :: context)) :
    (expEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning).kernel
        input =
      (estimatorMeaning.kernel input).map decodeLog decodeLog_measurable := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons logWeightFirstOrder (FirstOrderContext.cons result environment))
      (.real .nonneg) (.ret (Code.expOfLog (.var .head))) :=
    FirstOrderInterpretation.ret (Code.expOfLog_pure rfl)
  refine (FirstOrderInterpretation.kernel_bind_apply logWeightFirstOrder
      (expEstimateFirstOrder (environment := environment) (result := result) estimatorMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (estimatorMeaning.kernel input))
      (Kernel.ext fun value => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.expOfLog_pure rfl) retI
      (value, input)).trans ?_
  rw [expOfLog_eval rfl]
  simp only [phrase_eval, Var.get]

private theorem logReciprocalPair_pure (total : ty.total = true) :
    Pure (.pair (.projectFirst (.var .head))
      (Code.logOfNonneg (.projectSecond (.var .head))) :
      Val (.product ty (.real .nonneg) :: context) (.product ty LogWeightTy)) := by
  change Phrase.admitted _ = true
  simp [Code.logOfNonneg, Phrase.admitted, Ty.total, total]

private theorem negLogReciprocalPair_pure (total : ty.total = true) :
    Pure (.pair (.projectFirst (.var .head))
      (Code.negLogOfNonneg (.projectSecond (.var .head))) :
      Val (.product ty (.real .nonneg) :: context) (.product ty LogWeightTy)) := by
  change Phrase.admitted _ = true
  simp [Code.negLogOfNonneg, Phrase.admitted, Ty.total, total]

private theorem expReciprocalPair_pure (total : ty.total = true) :
    Pure (.pair (.projectFirst (.var .head))
      (Code.expOfLog (.projectSecond (.var .head))) :
      Val (.product ty LogWeightTy :: context) (.product ty (.real .nonneg))) := by
  change Phrase.admitted _ = true
  simp [Code.expOfLog, Phrase.admitted, Ty.total, total]

@[trust_claim] theorem logReciprocalFirstOrder
    {sampler : Code context .prob (.product ty (.real .nonneg))}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) sampler) :
    FirstOrderInterpretation environment (.product result logWeightFirstOrder)
      (Code.logReciprocal sampler) :=
  samplerMeaning.bind (FirstOrderInterpretation.ret (logReciprocalPair_pure result.total))

@[trust_claim] theorem logReciprocal_delivers
    {sampler : Code context .prob (.product ty (.real .nonneg))}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) sampler)
    (input : Env base context) :
    (logReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning).kernel
        input =
      (samplerMeaning.kernel input).map (fun draw => (draw.1, encodeLog draw.2))
        (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
          (MeasurableMap.comp encodeLog_measurable
            (Space.second_measurable result.space nonnegativeBorel))) := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result logWeightFirstOrder)
      (.ret (.pair (.projectFirst (.var .head))
        (Code.logOfNonneg (.projectSecond (.var .head))))) :=
    FirstOrderInterpretation.ret (logReciprocalPair_pure result.total)
  refine (FirstOrderInterpretation.kernel_bind_apply (.product result (.real .nonneg))
      (logReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
      (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (logReciprocalPair_pure result.total) retI
      (draw, input)).trans ?_
  have sndPure : Pure (.projectSecond (.var .head) :
      Val (.product ty (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, result.total]
  have evalPair :
      (Phrase.pair (.projectFirst (.var .head))
        (Code.logOfNonneg (.projectSecond (.var .head)))).eval base
          (logReciprocalPair_pure result.total) (draw, input) =
        (draw.1, encodeLog draw.2) := by
    refine Prod.ext (by simp only [phrase_eval, Var.get]) ?_
    simp only [phrase_eval]
    exact (logOfNonneg_eval sndPure (draw, input)).trans (by simp only [phrase_eval, Var.get])
  rw [evalPair]

@[trust_claim] theorem negLogReciprocalFirstOrder
    {sampler : Code context .prob (.product ty (.real .nonneg))}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) sampler) :
    FirstOrderInterpretation environment (.product result logWeightFirstOrder)
      (Code.negLogReciprocal sampler) :=
  samplerMeaning.bind (FirstOrderInterpretation.ret (negLogReciprocalPair_pure result.total))

@[trust_claim] theorem negLogReciprocal_delivers
    {sampler : Code context .prob (.product ty (.real .nonneg))}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) sampler)
    (input : Env base context) :
    (negLogReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning).kernel
        input =
      (samplerMeaning.kernel input).map (fun draw => (draw.1, negateLogValue (encodeLog draw.2)))
        (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
          (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
            (Space.second_measurable result.space nonnegativeBorel))) := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result logWeightFirstOrder)
      (.ret (.pair (.projectFirst (.var .head))
        (Code.negLogOfNonneg (.projectSecond (.var .head))))) :=
    FirstOrderInterpretation.ret (negLogReciprocalPair_pure result.total)
  refine (FirstOrderInterpretation.kernel_bind_apply (.product result (.real .nonneg))
      (negLogReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
      (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (negLogReciprocalPair_pure result.total) retI
      (draw, input)).trans ?_
  have sndPure : Pure (.projectSecond (.var .head) :
      Val (.product ty (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, result.total]
  have evalPair :
      (Phrase.pair (.projectFirst (.var .head))
        (Code.negLogOfNonneg (.projectSecond (.var .head)))).eval base
          (negLogReciprocalPair_pure result.total) (draw, input) =
        (draw.1, negateLogValue (encodeLog draw.2)) := by
    refine Prod.ext (by simp only [phrase_eval, Var.get]) ?_
    simp only [phrase_eval]
    exact (negLogOfNonneg_eval sndPure (draw, input)).trans (by simp only [phrase_eval, Var.get])
  rw [evalPair]

@[trust_claim] theorem expReciprocalFirstOrder
    {sampler : Code context .prob (.product ty LogWeightTy)}
    (samplerMeaning : FirstOrderInterpretation environment (.product result logWeightFirstOrder) sampler) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Code.expReciprocal sampler) :=
  samplerMeaning.bind (FirstOrderInterpretation.ret (expReciprocalPair_pure result.total))

@[trust_claim] theorem expReciprocal_delivers
    {sampler : Code context .prob (.product ty LogWeightTy)}
    (samplerMeaning : FirstOrderInterpretation environment (.product result logWeightFirstOrder) sampler)
    (input : Env base context) :
    (expReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning).kernel
        input =
      (samplerMeaning.kernel input).map (fun draw => (draw.1, decodeLog draw.2))
        (Space.pair_measurable (Space.first_measurable result.space logWeightFirstOrder.space)
          (MeasurableMap.comp decodeLog_measurable
            (Space.second_measurable result.space logWeightFirstOrder.space))) := by
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product result logWeightFirstOrder) environment)
      (.product result (.real .nonneg))
      (.ret (.pair (.projectFirst (.var .head))
        (Code.expOfLog (.projectSecond (.var .head))))) :=
    FirstOrderInterpretation.ret (expReciprocalPair_pure result.total)
  refine (FirstOrderInterpretation.kernel_bind_apply (.product result logWeightFirstOrder)
      (expReciprocalFirstOrder (environment := environment) (result := result) samplerMeaning)
      retI input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
      (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (expReciprocalPair_pure result.total) retI
      (draw, input)).trans ?_
  have sndPure : Pure (.projectSecond (.var .head) :
      Val (.product ty LogWeightTy :: context) LogWeightTy) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, result.total]
  have evalPair :
      (Phrase.pair (.projectFirst (.var .head))
        (Code.expOfLog (.projectSecond (.var .head)))).eval base
          (expReciprocalPair_pure result.total) (draw, input) =
        (draw.1, decodeLog draw.2) := by
    refine Prod.ext (by simp only [phrase_eval, Var.get]) ?_
    simp only [phrase_eval]
    exact (expOfLog_eval sndPure (draw, input)).trans (by simp only [phrase_eval, Var.get])
  rw [evalPair]

end FirstOrderLogCode

section LogRequests

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Interface delivering log-domain stochastic density estimates as `Prob (Unit ⊕ ℝ)`
Church code open in the point and context. -/
@[implicit_reducible, trust_claim] noncomputable def churchLogDensityEstimate (source : Space α)
    (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encoding : Encoding source environment) :
    Core.Request.Interface
      (Kernel (Space.product source point.space) logWeightFirstOrder.space) where
  Exhibit := Code (ty :: context) .prob LogWeightTy
  realizes program kernel :=
    ∃ reading : FirstOrderInterpretation
      (FirstOrderContext.cons point environment) logWeightFirstOrder program,
      reading.kernel.precomp (Encoding.extend point (inner := encoding)).encode
          (Encoding.extend point (inner := encoding)).measurable = kernel

/-- Guarantee for a log-domain density estimator: decoding via `exp` (`inl () ↦ 0`)
yields an unbiased estimate of the density at every parameter and point. -/
@[trust_claim] def unbiasedLogDensity {β : Type} {target : Space β} :
    Core.Guarantee (α → β → ENNReal)
      (Kernel (Space.product source target) logWeightFirstOrder.space) :=
  fun density estimator =>
    UnbiasedEstimate (fun pair => density pair.1 pair.2)
      (estimator.map decodeLog decodeLog_measurable)

/-- Encoded answer for a `Unit ⊕ ℝ` log-domain density estimator. -/
abbrev ChurchLogDensityEstimateAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (densityRequest (Exact.Encoded.churchDensityCode environment result encoding) reference)
        (churchLogDensityEstimate source environment result encoding) unbiasedLogDensity).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- Lift any nonnegative `DensityEstimate` answer into a `Unit ⊕ ℝ` log-domain
density estimator via `classify .positive` and `log`. -/
@[macro_inline, trust_claim] def logDensityEstimateOfEstimate
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {program : Code context grade ty}
    {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result grade program reference
      encoding) :
    ChurchLogDensityEstimateAnswer source environment result grade program reference encoding where
  exhibit := Code.logEstimate estimate.exhibit
  holds := by
    obtain ⟨target, estimator, denotes, ⟨density, isDensity, unbiased⟩, ⟨reading, kernelEq⟩⟩ :=
      estimate.holds
    let logReading := logEstimateFirstOrder (environment := environment) (result := result) reading
    refine ⟨target,
      logReading.kernel.precomp (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable,
      denotes, ⟨density, isDensity, ?_⟩, ⟨logReading, rfl⟩⟩
    have decodedEq :
        ((logReading.kernel.precomp (Encoding.extend result (inner := encoding)).encode
            (Encoding.extend result (inner := encoding)).measurable).map
          decodeLog decodeLog_measurable) = estimator := by
      rw [← kernelEq]
      apply Kernel.ext
      intro pair
      change (logReading.kernel ((Encoding.extend result (inner := encoding)).encode pair)).map
          decodeLog decodeLog_measurable =
        reading.kernel ((Encoding.extend result (inner := encoding)).encode pair)
      rw [logEstimate_delivers (environment := environment) (result := result) reading,
        Measure.map_comp]
      exact (Measure.map_congr_function _ _ _ (funext decodeLog_encodeLog)).trans
        (Measure.map_id _)
    change UnbiasedEstimate (fun pair : α × ty.denote base => density pair.1 pair.2) _
    rw [decodedEq]
    exact unbiased

/-- Convert a `Unit ⊕ ℝ` log-domain density estimator back to a nonnegative
`DensityEstimate` answer via `exp` (`inl () ↦ 0`). -/
@[macro_inline, trust_claim] def estimateOfLogDensityEstimate
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {program : Code context grade ty}
    {reference : Kernel source result.space}
    (logEstimate : ChurchLogDensityEstimateAnswer source environment result grade program reference
      encoding) :
    ChurchDensityEstimateAnswer source environment result grade program reference encoding where
  exhibit := Code.expEstimate logEstimate.exhibit
  holds := by
    obtain ⟨target, estimator, denotes, ⟨density, isDensity, unbiased⟩, ⟨reading, kernelEq⟩⟩ :=
      logEstimate.holds
    let expReading := expEstimateFirstOrder (environment := environment) (result := result) reading
    refine ⟨target,
      expReading.kernel.precomp (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable,
      denotes, ⟨density, isDensity, ?_⟩, ⟨expReading, rfl⟩⟩
    have same :
        expReading.kernel.precomp (Encoding.extend result (inner := encoding)).encode
            (Encoding.extend result (inner := encoding)).measurable =
          estimator.map decodeLog decodeLog_measurable := by
      rw [← kernelEq]
      apply Kernel.ext
      intro pair
      change expReading.kernel ((Encoding.extend result (inner := encoding)).encode pair) =
        (reading.kernel ((Encoding.extend result (inner := encoding)).encode pair)).map
          decodeLog decodeLog_measurable
      exact expEstimate_delivers (environment := environment) (result := result) reading _
    change UnbiasedEstimate (fun pair : α × ty.denote base => density pair.1 pair.2) _
    rw [same]
    exact unbiased

/-- Interface delivering a log-domain reciprocal sampler returning `(x, log r)`
in `ty × (Unit ⊕ ℝ)`. -/
@[implicit_reducible, trust_claim] noncomputable def churchLogReciprocalFamily (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encoding : Encoding source environment) :
    Core.Request.Interface
      (Kernel source (Space.product result.space logWeightFirstOrder.space)) where
  Exhibit := Code context .prob (.product ty LogWeightTy)
  realizes program kernel :=
    ∃ reading : FirstOrderInterpretation environment (.product result logWeightFirstOrder) program,
      reading.kernel.precomp encoding.encode encoding.measurable = kernel

/-- Log-domain strict reciprocal request: decoding the second coordinate via
`exp` (`inl () ↦ 0`) yields a strict reciprocal sampler. -/
@[implicit_reducible, trust_claim] def logStrictReciprocalRequest {β : Type} {target : Space β}
    (delivery : Core.Request.Interface (α → β → ENNReal)) (reference : Kernel source target)
    (interface : Core.Request.Interface
      (Kernel source (Space.product target logWeightFirstOrder.space))) :
    Core.Request (Kernel source target) :=
  Core.Request.request interface fun law sampler =>
    Core.Request.Sat
      (strictReciprocalRequest delivery reference
        (Core.Request.Interface.mk (Kernel source (Space.product target nonnegativeBorel))
          (fun _ _ => True)))
      law
      (sampler.map (fun draw => (draw.1, decodeLog draw.2))
        (Space.pair_measurable (Space.first_measurable target logWeightFirstOrder.space)
          (MeasurableMap.comp decodeLog_measurable
            (Space.second_measurable target logWeightFirstOrder.space))))

/-- Encoded answer for a `Unit ⊕ ℝ` log-domain strict reciprocal sampler. -/
abbrev ChurchLogStrictReciprocalAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context .prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((logStrictReciprocalRequest (Exact.Encoded.churchDensityCode environment result encoding)
        reference (churchLogReciprocalFamily source environment result encoding)).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- Lift any strict reciprocal sampler into a `Unit ⊕ ℝ` log-domain strict
reciprocal sampler via `classify .positive` and `log`. -/
@[macro_inline, trust_claim] def logStrictReciprocalOfStrict
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (strict : ChurchStrictReciprocalAnswer source environment result program reference encoding) :
    ChurchLogStrictReciprocalAnswer source environment result program reference encoding where
  exhibit := Code.logReciprocal strict.exhibit
  holds := by
    obtain ⟨target, sampler, denotes, satisfied, ⟨reading, kernelEq⟩⟩ := strict.holds
    let logReading := logReciprocalFirstOrder (environment := environment) (result := result) reading
    refine ⟨target, logReading.kernel.precomp encoding.encode encoding.measurable, denotes, ?_,
      ⟨logReading, rfl⟩⟩
    have decodedEq :
        (logReading.kernel.precomp encoding.encode encoding.measurable).map
            (fun draw => (draw.1, decodeLog draw.2))
            (Space.pair_measurable (Space.first_measurable result.space logWeightFirstOrder.space)
              (MeasurableMap.comp decodeLog_measurable
                (Space.second_measurable result.space logWeightFirstOrder.space))) =
          sampler := by
      rw [← kernelEq]
      apply Kernel.ext
      intro parameter
      change ((logReading.kernel (encoding.encode parameter)).map
          (fun draw => (draw.1, decodeLog draw.2)) _ :
          Measure (Space.product result.space nonnegativeBorel)) =
        reading.kernel (encoding.encode parameter)
      rw [logReciprocal_delivers (environment := environment) (result := result) reading]
      erw [Measure.map_comp]
      refine (Measure.map_congr_function _ _ _ (funext fun draw => ?_)).trans (Measure.map_id _)
      exact Prod.ext rfl (decodeLog_encodeLog draw.2)
    refine (Core.Request.pullback_sat _ _ _ _).mpr ?_
    change Core.Request.Sat (strictReciprocalRequest _ _ _) _ _
    erw [decodedEq]
    exact (Core.Request.pullback_sat _ _ _ _).mp satisfied

/-- Convert a `Unit ⊕ ℝ` log-domain strict reciprocal sampler back to a
nonnegative strict reciprocal sampler via `exp`. -/
@[macro_inline, trust_claim] def strictReciprocalOfLog
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (logStrict : ChurchLogStrictReciprocalAnswer source environment result program reference
      encoding) :
    ChurchStrictReciprocalAnswer source environment result program reference encoding where
  exhibit := Code.expReciprocal logStrict.exhibit
  holds := by
    obtain ⟨target, sampler, denotes, satisfied, ⟨reading, kernelEq⟩⟩ := logStrict.holds
    let expReading := expReciprocalFirstOrder (environment := environment) (result := result) reading
    refine ⟨target, expReading.kernel.precomp encoding.encode encoding.measurable, denotes, ?_,
      ⟨expReading, rfl⟩⟩
    have same :
        expReading.kernel.precomp encoding.encode encoding.measurable =
          sampler.map (fun draw => (draw.1, decodeLog draw.2))
            (Space.pair_measurable (Space.first_measurable result.space logWeightFirstOrder.space)
              (MeasurableMap.comp decodeLog_measurable
                (Space.second_measurable result.space logWeightFirstOrder.space))) := by
      rw [← kernelEq]
      apply Kernel.ext
      intro parameter
      change expReading.kernel (encoding.encode parameter) =
        (reading.kernel (encoding.encode parameter)).map (fun draw => (draw.1, decodeLog draw.2)) _
      exact expReciprocal_delivers (environment := environment) (result := result) reading _
    refine (Core.Request.pullback_sat _ _ _ _).mpr ?_
    change Core.Request.Sat (strictReciprocalRequest _ _ _) _ _
    erw [same]
    exact (Core.Request.pullback_sat _ _ _ _).mp satisfied

end LogRequests

section JensenBridge

universe u

/-- Monotonicity of certified signed integrals under almost-everywhere
inequality. -/
@[trust_claim] theorem hasRealIntegral_le_of_ae_le {Ω : Type u} {space : Space Ω}
    {measure : Measure space} {left right : Ω → Carrier} {leftVal rightVal : Carrier}
    (leftIntegral : HasRealIntegral measure left leftVal)
    (rightIntegral : HasRealIntegral measure right rightVal)
    (aeLe : measure.AE (fun ω => le (left ω) (right ω))) :
    le leftVal rightVal := by
  have diffIntegral := rightIntegral.sub leftIntegral
  obtain ⟨_, positive, negative, _, negativeInt, diffEq⟩ :=
    hasRealIntegral_iff_parts.mp diffIntegral
  have negZeroAe : measure.AE (fun ω =>
      ENNReal.ofReal (neg (sub (right ω) (left ω))) = ENNReal.zero) :=
    aeLe.mono fun ω hle => by
      have nonneg : le zero (sub (right ω) (left ω)) :=
        sub_nonnegative hle
      apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_monotone (neg_nonpositive_iff.mp nonneg)
  have negIntZero : lintegral measure (fun ω => ENNReal.ofReal (neg (sub (right ω) (left ω)))) =
      ENNReal.zero :=
    lintegral_eq_zero_of_ae_zero negZeroAe
  rw [negIntZero] at negativeInt
  have negMassZero : negative = NNReal.zero := ENNReal.finite_injective negativeInt.symm
  rw [negMassZero, NNReal.toReal_zero, sub_zero] at diffEq
  have subNonneg : le zero (sub rightVal leftVal) := by
    rw [diffEq]
    exact positive.property
  have shifted := (add_le_add_right_iff (shift := leftVal)).mpr subNonneg
  rwa [zero_add, sub_add_cancel] at shifted

private theorem hasRealIntegral_comap_of_map_eq {α β : Type u} {source : Space α} {target : Space β}
    {measure : Measure source} {pushed : Measure target} {mapFn : α → β}
    (mapMeas : MeasurableMap source target mapFn)
    (pushedEq : measure.map mapFn mapMeas = pushed)
    {integrand : β → Carrier} {val : Carrier}
    (cert : HasRealIntegral pushed integrand val) :
    HasRealIntegral measure (fun x => integrand (mapFn x)) val := by
  subst pushedEq
  obtain ⟨parts, hval⟩ := cert
  exact ⟨parts.comap mapMeas, hval⟩

/-- Core Jensen inequality for the logarithm of a positive random variable with
unit expectation: if `E[u] = 1` and `0 < u < ∞` almost surely, then
`E[log u] ≤ 0`. -/
@[trust_claim] theorem jensen_log_nonpos_of_unit_mean {Ω : Type u} {space : Space Ω}
    {measure : Measure space} (probability : Measure.IsProbability measure)
    {ratio : Ω → ENNReal} (ratioMeasurable : ENNRealMeasurable space ratio)
    (unitMean : lintegral measure ratio = ENNReal.one)
    (posFinite : measure.AE (fun ω => ratio ω ≠ ENNReal.zero ∧ ratio ω ≠ ENNReal.top))
    {val : Carrier}
    (logIntegralCert : HasRealIntegral measure (fun ω => logIntegral (ratio ω).toReal) val) :
    le val zero := by
  have toRealMeasurable : MeasurableMap space borel (fun ω => (ratio ω).toReal) :=
    MeasurableMap.comp toReal_measurable ratioMeasurable.measurableMap
  have ofRealEq : measure.AE (fun ω => ENNReal.ofReal (ratio ω).toReal = ratio ω) :=
    posFinite.mono fun ω h => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr h.2) with ⟨r, hr⟩
      rw [hr]
      exact ENNReal.ofReal_toReal_finite r
  have realMeanInt : lintegral measure (fun ω => ENNReal.ofReal (ratio ω).toReal) =
      ENNReal.ofReal one := by
    rw [lintegral_congr_ae ofRealEq, unitMean]
    exact ENNReal.ofReal_one.symm
  have meanCert : HasRealIntegral measure (fun ω => (ratio ω).toReal) one :=
    HasRealIntegral.of_lintegral_ofReal toRealMeasurable
      (fun ω => ENNReal.toReal_nonnegative (ratio ω)) (le_of_lt one_positive) realMeanInt
  have excessCert : HasRealIntegral measure (fun ω => sub (ratio ω).toReal one) zero := by
    have h := meanCert.sub (HasRealIntegral.const probability one)
    rwa [sub_self] at h
  have aeTangent : measure.AE (fun ω =>
      le (logIntegral (ratio ω).toReal) (sub (ratio ω).toReal one)) :=
    posFinite.mono fun ω h => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr h.2) with ⟨r, hr⟩
      have rNeZero : r ≠ NNReal.zero := fun h0 => h.1 (by rw [hr, h0]; rfl)
      have rPos : lt zero (ratio ω).toReal := by
        rw [hr]
        exact (NNReal.zero_lt_iff_ne_zero r).mpr rNeZero
      exact log_le_sub_one rPos
  exact hasRealIntegral_le_of_ae_le logIntegralCert excessCert aeTangent

/-- Pointwise Jensen upper bound for `log` of a positive finite-mean random
variable: if `E[w] = μ > 0` and `w > 0` almost surely, then `E[log w] ≤ log μ`. -/
@[trust_claim] theorem jensen_log_le_of_mean {measure : Measure nonnegativeBorel}
    (probability : Measure.IsProbability measure) {mean : NNReal} (meanPos : mean ≠ NNReal.zero)
    (meanEq : lintegral measure ENNReal.finite = ENNReal.finite mean)
    (posAe : measure.AE (fun weight => weight ≠ NNReal.zero))
    {val : Carrier}
    (logCert : HasRealIntegral measure (fun weight => logIntegral weight.toReal) val) :
    le val (logIntegral mean.toReal) := by
  have meanLt : lt zero mean.toReal := (NNReal.zero_lt_iff_ne_zero mean).mpr meanPos
  let ratio : NNReal → ENNReal := fun weight =>
    ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mean)) (ENNReal.finite weight)
  have ratioMeasurable : ENNRealMeasurable nonnegativeBorel ratio :=
    (ENNRealMeasurable.constant nonnegativeBorel (ENNReal.finite (NNReal.div NNReal.one mean))).mul
      (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))
  have unitMean : lintegral measure ratio = ENNReal.one := by
    rw [lintegral_smul _ _ (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel)),
      meanEq, ENNReal.finite_mul_finite, NNReal.div_mul_cancel NNReal.one meanPos]
    rfl
  have invNeZero : NNReal.div NNReal.one mean ≠ NNReal.zero := fun hz => by
    have h1 := congrArg (fun x => NNReal.mul x mean) hz
    rw [NNReal.div_mul_cancel NNReal.one meanPos, NNReal.zero_mul] at h1
    exact NNReal.one_ne_zero h1
  have ratioPosFinite : measure.AE (fun weight => ratio weight ≠ ENNReal.zero ∧ ratio weight ≠ ENNReal.top) :=
    posAe.mono fun weight wNeZero => by
      refine ⟨?_, ?_⟩
      · intro zeroRatio
        change ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mean)) (ENNReal.finite weight) =
          ENNReal.zero at zeroRatio
        rw [ENNReal.finite_mul_finite] at zeroRatio
        rcases NNReal.mul_eq_zero_iff.mp (ENNReal.finite_injective zeroRatio) with h1 | h2
        · exact invNeZero h1
        · exact wNeZero h2
      · change ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mean)) (ENNReal.finite weight) ≠
          ENNReal.top
        rw [ENNReal.finite_mul_finite]
        exact ENNReal.finite_ne_top _
  have shiftedCert : HasRealIntegral measure
      (fun weight => sub (logIntegral weight.toReal) (logIntegral mean.toReal))
      (sub val (logIntegral mean.toReal)) :=
    logCert.sub (HasRealIntegral.const probability (logIntegral mean.toReal))
  have ratioLogCert : HasRealIntegral measure (fun weight => logIntegral (ratio weight).toReal)
      (sub val (logIntegral mean.toReal)) := by
    have aeEq : measure.AE (fun weight =>
        logIntegral (ratio weight).toReal =
          sub (logIntegral weight.toReal) (logIntegral mean.toReal)) :=
      posAe.mono fun weight h0 => by
        have wLt : lt zero weight.toReal := (NNReal.zero_lt_iff_ne_zero weight).mpr h0
        have rToReal : (ratio weight).toReal = mul (inverse mean.toReal) weight.toReal := by
          change (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one mean))
            (ENNReal.finite weight)).toReal = _
          rw [ENNReal.finite_mul_finite]
          change (NNReal.mul (NNReal.div NNReal.one mean) weight).toReal = _
          rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, div_eq_mul_inverse, one_mul]
        rw [rToReal, log_mul (inverse mean.toReal) weight.toReal
            (inverse_of_positive_positive meanLt) wLt,
          log_inverse mean.toReal meanLt, add_comm, sub_eq_add_neg]
    have ratioLogMeas : MeasurableMap nonnegativeBorel borel
        (fun weight => logIntegral (ratio weight).toReal) :=
      MeasurableMap.comp Logarithm.log_measurable
        (MeasurableMap.comp toReal_measurable ratioMeasurable.measurableMap)
    obtain ⟨_, posM, negM, posInt, negInt, eqSub⟩ := hasRealIntegral_iff_parts.mp shiftedCert
    refine hasRealIntegral_iff_parts.mpr ⟨ratioLogMeas, posM, negM, ?_, ?_, eqSub⟩
    · rw [← posInt]
      exact lintegral_congr_ae (aeEq.mono fun w h => by dsimp only; rw [h])
    · rw [← negInt]
      exact lintegral_congr_ae (aeEq.mono fun w h => by dsimp only; rw [h])
  have nonpos := jensen_log_nonpos_of_unit_mean probability ratioMeasurable unitMean
    ratioPosFinite ratioLogCert
  have shifted := (add_le_add_right_iff (shift := logIntegral mean.toReal)).mpr nonpos
  rwa [sub_add_cancel, zero_add] at shifted

/-- Pointwise Jensen lower bound for `-log` of an unbiased density estimate at
a point `x`: `-log q(x) ≤ E[-log q̂(x)]`. -/
@[trust_claim] theorem unbiasedEstimate_jensen_neg_log_ge {α : Type u} {space : Space α}
    {density : α → ENNReal} {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator) {point : α} {mean : NNReal}
    (meanPos : mean ≠ NNReal.zero) (atPoint : density point = ENNReal.finite mean)
    (posAe : (estimator point).AE (fun weight => weight ≠ NNReal.zero))
    {val : Carrier}
    (negLogCert : HasRealIntegral (estimator point) (fun weight => neg (logIntegral weight.toReal)) val) :
    le (neg (logIntegral mean.toReal)) val := by
  have logCert : HasRealIntegral (estimator point) (fun weight => logIntegral weight.toReal) (neg val) :=
    negLogCert.neg.congr fun weight => neg_neg _
  have bound := jensen_log_le_of_mean (unbiased.probability point) meanPos
    ((unbiased.mean_eq point).trans atPoint) posAe logCert
  have flipped := neg_le_neg_iff.mpr bound
  rwa [neg_neg] at flipped

/-- Integrated Jensen upper bound for `-log` of an unbiased density estimator
evaluated along any outer probability measure `P`:
`E_{z ~ P}[-log q(z)] ≤ E_{z ~ P, q̂ ~ est(z)}[-log q̂(z)]`. -/
@[trust_claim] theorem unbiasedEstimate_semiproduct_jensen_neg_log_ge {α : Type u} {space : Space α}
    {law : Measure space} (lawProb : Measure.IsProbability law)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator)
    (densityPosFinite : law.AE (fun point => density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top))
    (estFinite : Kernel.IsSFinite estimator)
    (estPosAe : (law.semiproduct estimator estFinite).AE (fun pair => pair.2 ≠ NNReal.zero))
    {exactVal estVal : Carrier}
    (exactCert : HasRealIntegral law (fun point => neg (logIntegral (density point).toReal)) exactVal)
    (estCert : HasRealIntegral (law.semiproduct estimator estFinite)
      (fun pair => neg (logIntegral pair.2.toReal)) estVal) :
    le exactVal estVal := by
  let joint := law.semiproduct estimator estFinite
  have jointProb : Measure.IsProbability joint := by
    refine ⟨?_⟩
    have univEq : joint Set.univ = lintegral joint (fun _ => ENNReal.one) := by
      rw [lintegral_const, ENNReal.one_mul]
    rw [univEq, lintegral_semiproduct _ _ _ (ENNRealMeasurable.constant _ ENNReal.one)]
    have innerOne : (fun point => lintegral (estimator point) (fun _ => ENNReal.one)) =
        fun _ => ENNReal.one := funext fun point => by
      rw [lintegral_const, (unbiased.probability point).univ_eq_one, ENNReal.mul_one]
    rw [innerOne, lintegral_const, lawProb.univ_eq_one, ENNReal.mul_one]
  let invDensity : α → ENNReal := fun point =>
    ENNReal.finite (NNReal.div NNReal.one (NNReal.ofReal (density point).toReal))
  have ofRealDensityMeas : ENNRealMeasurable space (fun point => ENNReal.finite (NNReal.ofReal (density point).toReal)) :=
    ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable
      (MeasurableMap.comp toReal_measurable densityMeasurable.measurableMap)
  have invDensityMeas : ENNRealMeasurable space invDensity :=
    finite_weight_measurable (weight_inverse_measurable
      (nonnegative_measurable ofRealDensityMeas.measurableMap))
  let ratio : α × NNReal → ENNReal := fun pair =>
    ENNReal.mul (invDensity pair.1) (ENNReal.finite pair.2)
  have ratioMeas : ENNRealMeasurable (Space.product space nonnegativeBorel) ratio :=
    ENNRealMeasurable.mul (invDensityMeas.comp (Space.first_measurable space nonnegativeBorel))
      (finite_weight_measurable (Space.second_measurable space nonnegativeBorel))
  have unitMean : lintegral joint ratio = ENNReal.one := by
    rw [lintegral_semiproduct _ _ _ ratioMeas]
    have innerEq : law.AE (fun point =>
        lintegral (estimator point) (fun weight => ratio (point, weight)) = ENNReal.one) :=
      densityPosFinite.mono fun point h => by
        rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr h.2) with ⟨d, hd⟩
        have dNeZero : d ≠ NNReal.zero := fun h0 => h.1 (by rw [hd, h0]; rfl)
        change lintegral (estimator point) (fun weight =>
          ENNReal.mul (invDensity point) (ENNReal.finite weight)) = ENNReal.one
        rw [lintegral_smul _ _ (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel)),
          unbiased.mean_eq point, hd]
        dsimp only [invDensity]
        rw [hd, ENNReal.toReal_finite, NNReal.ofReal_toReal, ENNReal.finite_mul_finite,
          NNReal.div_mul_cancel NNReal.one dNeZero]
        rfl
    rw [lintegral_congr_ae innerEq, lintegral_const, lawProb.univ_eq_one, ENNReal.mul_one]
  have firstLaw : joint.map Prod.fst (Space.first_measurable space nonnegativeBorel) = law := by
    refine (Measure.eq_iff_lintegral _ _).mpr fun f mf => ?_
    rw [lintegral_map _ _ _ mf,
      lintegral_semiproduct _ _ _ (mf.comp (Space.first_measurable space nonnegativeBorel))]
    refine lintegral_congr _ fun point => ?_
    change lintegral (estimator point) (fun _ => f point) = f point
    rw [lintegral_const, (unbiased.probability point).univ_eq_one, ENNReal.mul_one]
  have densityLiftAe : joint.AE (fun pair =>
      density pair.1 ≠ ENNReal.zero ∧ density pair.1 ≠ ENNReal.top) := by
    have setMeas : space.Measurable (fun point => density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top) :=
      space.inter
        (space.complement (densityMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero)))
        (space.complement (densityMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.top)))
    exact (Measure.ae_map_iff Prod.fst (Space.first_measurable space nonnegativeBorel) setMeas).mp
      (firstLaw.symm ▸ densityPosFinite)
  have ratioPosFinite : joint.AE (fun pair => ratio pair ≠ ENNReal.zero ∧ ratio pair ≠ ENNReal.top) :=
    (densityLiftAe.and estPosAe).mono fun pair ⟨⟨h0, htop⟩, wNeZero⟩ => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr htop) with ⟨d, hd⟩
      have dNeZero : d ≠ NNReal.zero := fun hz => h0 (by rw [hd, hz]; rfl)
      have invEq : invDensity pair.1 = ENNReal.finite (NNReal.div NNReal.one d) := by
        show ENNReal.finite (NNReal.div NNReal.one (NNReal.ofReal (density pair.1).toReal)) = _
        rw [hd, ENNReal.toReal_finite, NNReal.ofReal_toReal]
      have invNeZero : NNReal.div NNReal.one d ≠ NNReal.zero := fun hz => by
        have h1 := congrArg (fun x => NNReal.mul x d) hz
        rw [NNReal.div_mul_cancel NNReal.one dNeZero, NNReal.zero_mul] at h1
        exact NNReal.one_ne_zero h1
      refine ⟨?_, ?_⟩
      · intro rZero
        rw [show ratio pair = ENNReal.mul (invDensity pair.1) (ENNReal.finite pair.2) from rfl,
          invEq, ENNReal.finite_mul_finite] at rZero
        rcases NNReal.mul_eq_zero_iff.mp (ENNReal.finite_injective rZero) with h1 | h2
        · exact invNeZero h1
        · exact wNeZero h2
      · rw [show ratio pair = ENNReal.mul (invDensity pair.1) (ENNReal.finite pair.2) from rfl,
          invEq, ENNReal.finite_mul_finite]
        exact ENNReal.finite_ne_top _
  have pulledExact : HasRealIntegral joint (fun pair => neg (logIntegral (density pair.1).toReal))
      exactVal :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable space nonnegativeBorel) firstLaw exactCert
  have diffCert : HasRealIntegral joint
      (fun pair => sub (neg (logIntegral (density pair.1).toReal)) (neg (logIntegral pair.2.toReal)))
      (sub exactVal estVal) :=
    pulledExact.sub estCert
  have ratioLogMeas : MeasurableMap (Space.product space nonnegativeBorel) borel
      (fun pair => logIntegral (ratio pair).toReal) :=
    MeasurableMap.comp Logarithm.log_measurable
      (MeasurableMap.comp toReal_measurable ratioMeas.measurableMap)
  have aeLogEq : joint.AE (fun pair =>
      logIntegral (ratio pair).toReal =
        sub (neg (logIntegral (density pair.1).toReal)) (neg (logIntegral pair.2.toReal))) :=
    (densityLiftAe.and estPosAe).mono fun pair ⟨⟨h0, htop⟩, wNeZero⟩ => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr htop) with ⟨d, hd⟩
      have dNeZero : d ≠ NNReal.zero := fun hz => h0 (by rw [hd, hz]; rfl)
      have dLt : lt zero d.toReal := (NNReal.zero_lt_iff_ne_zero d).mpr dNeZero
      have wLt : lt zero pair.2.toReal := (NNReal.zero_lt_iff_ne_zero pair.2).mpr wNeZero
      have ratioVal : (ratio pair).toReal = mul (inverse d.toReal) pair.2.toReal := by
        show (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.ofReal (density pair.1).toReal)))
          (ENNReal.finite pair.2)).toReal = _
        rw [hd, ENNReal.toReal_finite, NNReal.ofReal_toReal, ENNReal.finite_mul_finite]
        change (NNReal.mul (NNReal.div NNReal.one d) pair.2).toReal = _
        rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, div_eq_mul_inverse, one_mul]
      rw [ratioVal, hd,
        log_mul (inverse d.toReal) pair.2.toReal (inverse_of_positive_positive dLt) wLt,
        log_inverse d.toReal dLt, sub_eq_add_neg, neg_neg]
      rfl
  have ratioLogCert : HasRealIntegral joint (fun pair => logIntegral (ratio pair).toReal)
      (sub exactVal estVal) := by
    obtain ⟨_, posM, negM, posInt, negInt, eqSub⟩ := hasRealIntegral_iff_parts.mp diffCert
    refine hasRealIntegral_iff_parts.mpr ⟨ratioLogMeas, posM, negM, ?_, ?_, eqSub⟩
    · rw [← posInt]
      exact lintegral_congr_ae (aeLogEq.mono fun p h => by dsimp only; rw [h])
    · rw [← negInt]
      exact lintegral_congr_ae (aeLogEq.mono fun p h => by dsimp only; rw [h])
  have nonpos := jensen_log_nonpos_of_unit_mean jointProb ratioMeas unitMean
    ratioPosFinite ratioLogCert
  have shifted := (add_le_add_right_iff (shift := estVal)).mpr nonpos
  rwa [sub_add_cancel, zero_add] at shifted

/-- Integrated Jensen lower bound for `log` of an unbiased density estimator:
`E_{z ~ P, q̂ ~ est(z)}[log q̂(z)] ≤ E_{z ~ P}[log q(z)]`. -/
@[trust_claim] theorem unbiasedEstimate_semiproduct_jensen_log_le {α : Type u} {space : Space α}
    {law : Measure space} (lawProb : Measure.IsProbability law)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator)
    (densityPosFinite : law.AE (fun point => density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top))
    (estFinite : Kernel.IsSFinite estimator)
    (estPosAe : (law.semiproduct estimator estFinite).AE (fun pair => pair.2 ≠ NNReal.zero))
    {exactVal estVal : Carrier}
    (exactCert : HasRealIntegral law (fun point => logIntegral (density point).toReal) exactVal)
    (estCert : HasRealIntegral (law.semiproduct estimator estFinite)
      (fun pair => logIntegral pair.2.toReal) estVal) :
    le estVal exactVal := by
  have bound := unbiasedEstimate_semiproduct_jensen_neg_log_ge lawProb densityMeasurable unbiased
    densityPosFinite estFinite estPosAe exactCert.neg estCert.neg
  exact neg_le_neg_iff.mp bound

/-- Soundness of the `Unit ⊕ ℝ` zero-support sentinel: where the true density
vanishes, any unbiased estimator maps through `encodeLog` to `Sum.inl ()`
almost surely. -/
@[trust_claim] theorem unbiasedEstimate_log_inl_of_zero {α : Type} {space : Space α}
    {density : α → ENNReal} {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator) {point : α}
    (vanishing : density point = ENNReal.zero) :
    (estimator point).map encodeLog encodeLog_measurable
        (fun value => value = Sum.inl ()) = ENNReal.one := by
  have inlMeas : logWeightFirstOrder.space.Measurable (fun value => value = Sum.inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyRight : Set.preimage Sum.inr (fun value : LogWeightTy.denote base => value = Sum.inl ()) =
        Set.empty := Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    rw [emptyRight]
    exact (realSpace .all).empty
  have nullPos := estimate_null_of_density_zero unbiased vanishing
  have preEq : Set.preimage encodeLog (fun value => value = Sum.inl ()) =
      Set.complement (fun weight : NNReal => weight ≠ NNReal.zero) :=
    Set.ext fun w => by
      show encodeLog w = Sum.inl () ↔ ¬(w ≠ NNReal.zero)
      rw [encodeLog_eq_inl_iff]
      exact ⟨fun h hn => hn h, fun h => Classical.byContradiction h⟩
  rw [Measure.map_apply _ _ encodeLog_measurable inlMeas, preEq]
  have complementSum := Measure.add_complement (estimator point)
    (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
  rw [nullPos, ENNReal.zero_add, (unbiased.probability point).univ_eq_one] at complementSum
  exact complementSum

/-- Missing-support witness in `Unit ⊕ ℝ`: if `P` assigns positive measure to
`{q = 0}`, then drawing `(z, w) ~ P ⋉ est` produces `encodeLog w = Sum.inl ()`
with positive probability. -/
@[trust_claim] theorem unbiasedEstimate_missing_support_pos_inl {α : Type} {space : Space α}
    {law : Measure space} {density : α → ENNReal}
    {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator)
    (estFinite : Kernel.IsSFinite estimator)
    (missing : law (fun point => density point = ENNReal.zero) ≠ ENNReal.zero) :
    (law.semiproduct estimator estFinite) (fun pair => encodeLog pair.2 = Sum.inl ()) ≠
      ENNReal.zero := by
  have inlMeas : nonnegativeBorel.Measurable (fun weight => encodeLog weight = Sum.inl ()) := by
    have eqZero : (fun weight => encodeLog weight = Sum.inl ()) =
        Set.complement (fun weight : NNReal => weight ≠ NNReal.zero) :=
      Set.ext fun w => by
        rw [encodeLog_eq_inl_iff]
        exact ⟨fun h hn => hn h, fun h => Classical.byContradiction h⟩
    rw [eqZero]
    exact nonnegativeBorel.complement
      (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
  have pairMeas : (Space.product space nonnegativeBorel).Measurable
      (fun pair => encodeLog pair.2 = Sum.inl ()) :=
    Space.second_measurable space nonnegativeBorel inlMeas
  have indMeas : ENNRealMeasurable (Space.product space nonnegativeBorel)
      (ennrealIndicator (fun pair : α × NNReal => encodeLog pair.2 = Sum.inl ())
        (fun _ => ENNReal.one)) :=
    ENNRealMeasurable.indicator pairMeas (ENNRealMeasurable.constant _ ENNReal.one)
  intro jointZero
  rw [apply_eq_lintegral_indicator _ pairMeas, lintegral_semiproduct _ _ _ indMeas] at jointZero
  have aeZero := (lintegral_eq_zero_iff
    (Kernel.lintegral_measurable_joint estimator estFinite indMeas)).mp jointZero
  have zeroSubset : ∀ point, density point = ENNReal.zero →
      lintegral (estimator point) (fun weight =>
        ennrealIndicator (fun pair : α × NNReal => encodeLog pair.2 = Sum.inl ())
          (fun _ => ENNReal.one) (point, weight)) ≠ ENNReal.zero := by
    intro point hzero hlin
    have hprob := unbiasedEstimate_log_inl_of_zero unbiased hzero
    have inlSpaceMeas : logWeightFirstOrder.space.Measurable (fun value => value = Sum.inl ()) := by
      refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
      have emptyRight : Set.preimage Sum.inr (fun value : LogWeightTy.denote base => value = Sum.inl ()) =
          Set.empty := Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
      rw [emptyRight]
      exact (realSpace .all).empty
    rw [Measure.map_apply _ _ encodeLog_measurable inlSpaceMeas] at hprob
    change (estimator point) (fun weight => encodeLog weight = Sum.inl ()) = ENNReal.one at hprob
    rw [apply_eq_lintegral_indicator _ inlMeas] at hprob
    have sameInd : (fun weight =>
        ennrealIndicator (fun pair : α × NNReal => encodeLog pair.2 = Sum.inl ())
          (fun _ => ENNReal.one) (point, weight)) =
        ennrealIndicator (fun weight => encodeLog weight = Sum.inl ())
          (fun _ => ENNReal.one) := rfl
    rw [sameInd] at hlin
    rw [hlin] at hprob
    exact NNReal.one_ne_zero (ENNReal.finite_injective hprob.symm)
  have nullMissing : law (fun point => density point = ENNReal.zero) = ENNReal.zero :=
    Measure.NullSet.mono aeZero fun point hzero hlin => zeroSubset point hzero hlin
  exact missing nullMissing

/-- For any strict reciprocal sampler of `Q` with density `q` against `ν`, the
product `q(z') · r̂` has exact expectation `1`. -/
@[trust_claim] theorem strictReciprocal_expected_product_eq_one {α : Type u} {space : Space α}
    {reference target : Measure space}
    {sampler : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference target sampler)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity target reference density)
    (properlyWeighted : ProperlyWeighted
      (reference.restrict fun point => density point ≠ ENNReal.zero) sampler) :
    lintegral sampler (fun draw => ENNReal.mul (density draw.1) (ENNReal.finite draw.2)) =
      ENNReal.one := by
  have comm : (fun draw : α × NNReal => ENNReal.mul (density draw.1) (ENNReal.finite draw.2)) =
      fun draw => ENNReal.mul (drawWeight draw) (density draw.1) :=
    funext fun draw => ENNReal.mul_comm _ _
  rw [comm]
  have weighted := (properlyWeighted_iff_lintegral.mp properlyWeighted).2 density densityMeasurable
  rw [weighted]
  have supportMeas : space.Measurable (fun point => density point ≠ ENNReal.zero) :=
    space.complement (densityMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero))
  rw [← lintegral_indicator _ _ supportMeas]
  have indEq : ennrealIndicator (fun point => density point ≠ ENNReal.zero) density = density := by
    funext point
    by_cases h0 : density point = ENNReal.zero
    · rw [ennrealIndicator_of_not_mem (region := fun p => density p ≠ ENNReal.zero)
        (fun hn => hn h0), h0]
    · rw [ennrealIndicator_of_mem (region := fun p => density p ≠ ENNReal.zero) h0]
  rw [indEq]
  have total := congrArg (fun m : Measure space => m Set.univ) isDensity
  rw [Measure.withDensity_apply reference density space.univ, Measure.restrict_univ] at total
  rw [← total, strict.probability.univ_eq_one]

/-- Under a strict reciprocal sampler, the target density at the drawn point is
almost surely positive and finite. -/
@[trust_claim] theorem strictReciprocal_ae_density_pos_finite {α : Type u} {space : Space α}
    {reference target : Measure space}
    {sampler : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference target sampler)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity target reference density)
    (finiteAe : reference.AE (fun point => density point ≠ ENNReal.top)) :
    sampler.AE (fun draw => density draw.1 ≠ ENNReal.zero ∧ density draw.1 ≠ ENNReal.top) := by
  have zeroMeas : space.Measurable (fun point => density point = ENNReal.zero) :=
    densityMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have topMeas : space.Measurable (fun point => density point = ENNReal.top) :=
    densityMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.top)
  have targetPos : target.AE (fun point => density point ≠ ENNReal.zero) := by
    have zeroNull : target (fun point => density point = ENNReal.zero) = ENNReal.zero := by
      rw [isDensity, Measure.withDensity_apply_eq_zero_iff densityMeasurable zeroMeas]
      have empty : Set.inter (fun point => density point = ENNReal.zero)
          (fun point => density point ≠ ENNReal.zero) = Set.empty :=
        Set.ext fun _ => ⟨fun h => h.2 h.1, False.elim⟩
      rw [empty]
      exact reference.empty_apply
    exact Measure.NullSet.mono zeroNull fun point h => Classical.byContradiction h
  have targetFinite : target.AE (fun point => density point ≠ ENNReal.top) := by
    have refTopNull : reference (fun point => density point = ENNReal.top) = ENNReal.zero :=
      Measure.NullSet.mono finiteAe fun point h hne => hne h
    have topNull : target (fun point => density point = ENNReal.top) = ENNReal.zero := by
      rw [isDensity]
      exact Measure.NullSet.withDensity refTopNull density
    exact Measure.NullSet.mono topNull fun point h => Classical.byContradiction h
  have targetGood := targetPos.and targetFinite
  have goodMeas : space.Measurable (fun point => density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top) :=
    space.inter (space.complement zeroMeas) (space.complement topMeas)
  exact (Measure.ae_map_iff Prod.fst (Space.first_measurable space nonnegativeBorel) goodMeas).mp
    (strict.marginal.symm ▸ targetGood)

/-- Jensen inequality for a strict reciprocal sampler:
`E_{z' ~ Q}[log q(z')] ≤ E_{(z', r̂) ~ sampler}[-log r̂]`. -/
@[trust_claim] theorem strictReciprocal_jensen_neg_log_ge {α : Type u} {space : Space α}
    {reference target : Measure space}
    {sampler : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference target sampler)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity target reference density)
    (finiteAe : reference.AE (fun point => density point ≠ ENNReal.top))
    (properlyWeighted : ProperlyWeighted
      (reference.restrict fun point => density point ≠ ENNReal.zero) sampler)
    (weightPosAe : sampler.AE (fun draw => draw.2 ≠ NNReal.zero))
    {exactNegEntropy estNegLog : Carrier}
    (entropyCert : HasRealIntegral target (fun point => logIntegral (density point).toReal)
      exactNegEntropy)
    (estCert : HasRealIntegral sampler (fun draw => neg (logIntegral draw.2.toReal)) estNegLog) :
    le exactNegEntropy estNegLog := by
  let ratio : α × NNReal → ENNReal := fun draw =>
    ENNReal.mul (density draw.1) (ENNReal.finite draw.2)
  have ratioMeas : ENNRealMeasurable (Space.product space nonnegativeBorel) ratio :=
    ENNRealMeasurable.mul (densityMeasurable.comp (Space.first_measurable space nonnegativeBorel))
      (finite_weight_measurable (Space.second_measurable space nonnegativeBorel))
  have unitMean := strictReciprocal_expected_product_eq_one strict densityMeasurable isDensity
    properlyWeighted
  have densityGood := strictReciprocal_ae_density_pos_finite strict densityMeasurable isDensity
    finiteAe
  have ratioPosFinite : sampler.AE (fun draw => ratio draw ≠ ENNReal.zero ∧ ratio draw ≠ ENNReal.top) :=
    (densityGood.and weightPosAe).mono fun draw ⟨⟨h0, htop⟩, wNeZero⟩ => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr htop) with ⟨d, hd⟩
      have dNeZero : d ≠ NNReal.zero := fun hz => h0 (by rw [hd, hz]; rfl)
      refine ⟨?_, ?_⟩
      · intro rZero
        rw [show ratio draw = ENNReal.mul (density draw.1) (ENNReal.finite draw.2) from rfl,
          hd, ENNReal.finite_mul_finite] at rZero
        rcases NNReal.mul_eq_zero_iff.mp (ENNReal.finite_injective rZero) with h1 | h2
        · exact dNeZero h1
        · exact wNeZero h2
      · rw [show ratio draw = ENNReal.mul (density draw.1) (ENNReal.finite draw.2) from rfl,
          hd, ENNReal.finite_mul_finite]
        exact ENNReal.finite_ne_top _
  have pulledEntropy : HasRealIntegral sampler
      (fun draw => logIntegral (density draw.1).toReal) exactNegEntropy :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable space nonnegativeBorel) strict.marginal
      entropyCert
  have diffCert : HasRealIntegral sampler
      (fun draw => sub (logIntegral (density draw.1).toReal) (neg (logIntegral draw.2.toReal)))
      (sub exactNegEntropy estNegLog) :=
    pulledEntropy.sub estCert
  have ratioLogMeas : MeasurableMap (Space.product space nonnegativeBorel) borel
      (fun draw => logIntegral (ratio draw).toReal) :=
    MeasurableMap.comp Logarithm.log_measurable
      (MeasurableMap.comp toReal_measurable ratioMeas.measurableMap)
  have aeLogEq : sampler.AE (fun draw =>
      logIntegral (ratio draw).toReal =
        sub (logIntegral (density draw.1).toReal) (neg (logIntegral draw.2.toReal))) :=
    (densityGood.and weightPosAe).mono fun draw ⟨⟨h0, htop⟩, wNeZero⟩ => by
      rcases ENNReal.exists_finite_of_finite (ENNReal.finite_iff_ne_top.mpr htop) with ⟨d, hd⟩
      have dNeZero : d ≠ NNReal.zero := fun hz => h0 (by rw [hd, hz]; rfl)
      have dLt : lt zero d.toReal := (NNReal.zero_lt_iff_ne_zero d).mpr dNeZero
      have wLt : lt zero draw.2.toReal := (NNReal.zero_lt_iff_ne_zero draw.2).mpr wNeZero
      have ratioVal : (ratio draw).toReal = mul d.toReal draw.2.toReal := by
        show (ENNReal.mul (density draw.1) (ENNReal.finite draw.2)).toReal = _
        rw [hd, ENNReal.finite_mul_finite]
        exact NNReal.toReal_mul d draw.2
      rw [ratioVal, hd, log_mul d.toReal draw.2.toReal dLt wLt, sub_eq_add_neg, neg_neg]
      rfl
  have ratioLogCert : HasRealIntegral sampler (fun draw => logIntegral (ratio draw).toReal)
      (sub exactNegEntropy estNegLog) := by
    obtain ⟨_, posM, negM, posInt, negInt, eqSub⟩ := hasRealIntegral_iff_parts.mp diffCert
    refine hasRealIntegral_iff_parts.mpr ⟨ratioLogMeas, posM, negM, ?_, ?_, eqSub⟩
    · rw [← posInt]
      exact lintegral_congr_ae (aeLogEq.mono fun d h => by dsimp only; rw [h])
    · rw [← negInt]
      exact lintegral_congr_ae (aeLogEq.mono fun d h => by dsimp only; rw [h])
  have nonpos := jensen_log_nonpos_of_unit_mean properlyWeighted.probability ratioMeas unitMean
    ratioPosFinite ratioLogCert
  have shifted := (add_le_add_right_iff (shift := estNegLog)).mpr nonpos
  rwa [sub_add_cancel, zero_add] at shifted

/-- Stochastic ELBO lower bound from a strict reciprocal sampler:
`E_{(z', r̂) ~ sampler}[log p̃(z') + log r̂] ≤ E_{z' ~ Q}[log p̃(z') - log q(z')]`. -/
@[trust_claim] theorem strictReciprocal_jensen_elbo_le {α : Type u} {space : Space α}
    {reference target : Measure space}
    {sampler : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference target sampler)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity target reference density)
    (finiteAe : reference.AE (fun point => density point ≠ ENNReal.top))
    (properlyWeighted : ProperlyWeighted
      (reference.restrict fun point => density point ≠ ENNReal.zero) sampler)
    (weightPosAe : sampler.AE (fun draw => draw.2 ≠ NNReal.zero))
    {logTarget : α → Carrier} {targetVal exactNegEntropy estNegLog : Carrier}
    (targetCert : HasRealIntegral target logTarget targetVal)
    (entropyCert : HasRealIntegral target (fun point => logIntegral (density point).toReal)
      exactNegEntropy)
    (estCert : HasRealIntegral sampler (fun draw => neg (logIntegral draw.2.toReal)) estNegLog) :
    HasRealIntegral sampler (fun draw => add (logTarget draw.1) (logIntegral draw.2.toReal))
        (sub targetVal estNegLog) ∧
      HasRealIntegral target (fun point => sub (logTarget point) (logIntegral (density point).toReal))
        (sub targetVal exactNegEntropy) ∧
      le (sub targetVal estNegLog) (sub targetVal exactNegEntropy) := by
  have pulledTarget : HasRealIntegral sampler (fun draw => logTarget draw.1) targetVal :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable space nonnegativeBorel) strict.marginal
      targetCert
  have logCert : HasRealIntegral sampler (fun draw => logIntegral draw.2.toReal) (neg estNegLog) :=
    estCert.neg.congr fun draw => neg_neg _
  have stochCert : HasRealIntegral sampler
      (fun draw => add (logTarget draw.1) (logIntegral draw.2.toReal))
      (sub targetVal estNegLog) := by
    rw [sub_eq_add_neg]
    exact pulledTarget.add logCert
  have exactElboCert := targetCert.sub entropyCert
  have bound := strictReciprocal_jensen_neg_log_ge strict densityMeasurable isDensity finiteAe
    properlyWeighted weightPosAe entropyCert estCert
  refine ⟨stochCert, exactElboCert, ?_⟩
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (add_le_add_left_iff (shift := targetVal)).mpr (neg_le_neg_iff.mpr bound)

/-- Combined AIDE / stochastic symmetrized cross-entropy upper bound:
for an unbiased density estimator `est` of `q` evaluated under `P` and a strict
reciprocal sampler `sampler` of `Q`,
`E_P[-log q] + E_Q[log q] ≤ E_{P ⋉ est}[-log q̂] + E_sampler[-log r̂]`. -/
@[trust_claim] theorem aide_log_estimate_strictReciprocal_ge {α : Type u} {space : Space α}
    {reference targetLaw approxLaw : Measure space}
    (targetProb : Measure.IsProbability targetLaw)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity approxLaw reference density)
    (finiteAe : reference.AE (fun point => density point ≠ ENNReal.top))
    {estimator : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate density estimator)
    (estFinite : Kernel.IsSFinite estimator)
    {sampler : Measure (Space.product space nonnegativeBorel)}
    (strict : StrictReciprocal reference approxLaw sampler)
    (properlyWeighted : ProperlyWeighted
      (reference.restrict fun point => density point ≠ ENNReal.zero) sampler)
    (targetPosFinite : targetLaw.AE (fun point =>
      density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top))
    (estPosAe : (targetLaw.semiproduct estimator estFinite).AE (fun pair => pair.2 ≠ NNReal.zero))
    (weightPosAe : sampler.AE (fun draw => draw.2 ≠ NNReal.zero))
    {fwdExact fwdEst revExact revEst : Carrier}
    (fwdExactCert : HasRealIntegral targetLaw
      (fun point => neg (logIntegral (density point).toReal)) fwdExact)
    (fwdEstCert : HasRealIntegral (targetLaw.semiproduct estimator estFinite)
      (fun pair => neg (logIntegral pair.2.toReal)) fwdEst)
    (revExactCert : HasRealIntegral approxLaw
      (fun point => logIntegral (density point).toReal) revExact)
    (revEstCert : HasRealIntegral sampler
      (fun draw => neg (logIntegral draw.2.toReal)) revEst) :
    le (add fwdExact revExact) (add fwdEst revEst) := by
  have fwdLe := unbiasedEstimate_semiproduct_jensen_neg_log_ge targetProb densityMeasurable unbiased
    targetPosFinite estFinite estPosAe fwdExactCert fwdEstCert
  have revLe := strictReciprocal_jensen_neg_log_ge strict densityMeasurable isDensity finiteAe
    properlyWeighted weightPosAe revExactCert revEstCert
  exact le_trans ((add_le_add_right_iff (shift := revExact)).mpr fwdLe)
    ((add_le_add_left_iff (shift := fwdEst)).mpr revLe)

/-- Log-domain Jensen upper bound directly in `Unit ⊕ ℝ` coordinates: for a
log-domain unbiased density estimator (`estimator.map decodeLog` unbiased for
`density`), `E_P[-log q] ≤ E_{P ⋉ estimator}[-realOfLog l]`. -/
@[trust_claim] theorem logEstimate_semiproduct_jensen_neg_log_ge {α : Type} {space : Space α}
    {law : Measure space} (lawProb : Measure.IsProbability law)
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    {estimator : Kernel space logWeightFirstOrder.space}
    (unbiased : UnbiasedEstimate density (estimator.map decodeLog decodeLog_measurable))
    (densityPosFinite : law.AE (fun point => density point ≠ ENNReal.zero ∧ density point ≠ ENNReal.top))
    (estFinite : Kernel.IsSFinite estimator)
    (estPosAe : (law.semiproduct estimator estFinite).AE (fun pair => pair.2 ≠ Sum.inl ()))
    {exactVal estVal : Carrier}
    (exactCert : HasRealIntegral law (fun point => neg (logIntegral (density point).toReal)) exactVal)
    (estCert : HasRealIntegral (law.semiproduct estimator estFinite)
      (fun pair => neg (realOfLog pair.2)) estVal) :
    le exactVal estVal := by
  let decodedK : Kernel space nonnegativeBorel := estimator.map decodeLog decodeLog_measurable
  have decodedFinite : Kernel.IsSFinite decodedK := estFinite.map decodeLog decodeLog_measurable
  let pairMap : α × LogWeightTy.denote base → α × NNReal := fun pair => (pair.1, decodeLog pair.2)
  have pairMapMeas : MeasurableMap (Space.product space logWeightFirstOrder.space)
      (Space.product space nonnegativeBorel) pairMap :=
    Space.pair_measurable (Space.first_measurable space logWeightFirstOrder.space)
      (MeasurableMap.comp decodeLog_measurable
        (Space.second_measurable space logWeightFirstOrder.space))
  have pushJoint : (law.semiproduct estimator estFinite).map pairMap pairMapMeas =
      law.semiproduct decodedK decodedFinite := by
    refine (Measure.eq_iff_lintegral _ _).mpr fun f mf => ?_
    rw [lintegral_map _ _ _ mf, lintegral_semiproduct _ _ _ (mf.comp pairMapMeas),
      lintegral_semiproduct _ _ _ mf]
    refine lintegral_congr _ fun point => ?_
    rw [Kernel.map_apply, lintegral_map _ _ _ (mf.comp (Kernel.pair_left_measurable point))]
  have decodedPosAe : (law.semiproduct decodedK decodedFinite).AE (fun pair => pair.2 ≠ NNReal.zero) := by
    rw [← pushJoint]
    have posMeas : (Space.product space nonnegativeBorel).Measurable
        (fun pair : α × NNReal => pair.2 ≠ NNReal.zero) :=
      Space.second_measurable space nonnegativeBorel
        (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
    refine (Measure.ae_map_iff pairMap pairMapMeas posMeas).mpr ?_
    exact estPosAe.mono fun pair hne h0 => hne (by
      have enc := congrArg encodeLog h0
      rw [encodeLog_decodeLog, encodeLog_zero] at enc
      exact enc)
  have decodedCert : HasRealIntegral (law.semiproduct decodedK decodedFinite)
      (fun pair => neg (logIntegral pair.2.toReal)) estVal := by
    rw [← pushJoint]
    refine HasRealIntegral.map pairMapMeas ?_ ?_
    · exact MeasurableMap.comp neg_measurable
        (MeasurableMap.comp Logarithm.log_measurable
          (MeasurableMap.comp toReal_measurable
            (finite_weight_measurable (Space.second_measurable space nonnegativeBorel)).measurableMap))
    · exact estCert.congr fun pair => congrArg neg (realOfLog_eq_log_decodeLog pair.2)
  exact unbiasedEstimate_semiproduct_jensen_neg_log_ge lawProb densityMeasurable unbiased
    densityPosFinite decodedFinite decodedPosAe exactCert decodedCert

/-- Log-domain Jensen lower bound for a `Unit ⊕ ℝ` strict reciprocal sampler:
`E_{z' ~ Q}[log q(z')] ≤ E_{(z', l) ~ logSampler}[-realOfLog l]`. -/
@[trust_claim] theorem logStrictReciprocal_jensen_neg_log_ge {α : Type} {space : Space α}
    {reference target : Measure space}
    {logSampler : Measure (Space.product space logWeightFirstOrder.space)}
    (strict : StrictReciprocal reference target
      (logSampler.map (fun draw => (draw.1, decodeLog draw.2))
        (Space.pair_measurable (Space.first_measurable space logWeightFirstOrder.space)
          (MeasurableMap.comp decodeLog_measurable
            (Space.second_measurable space logWeightFirstOrder.space)))))
    {density : α → ENNReal} (densityMeasurable : ENNRealMeasurable space density)
    (isDensity : Measure.IsDensity target reference density)
    (finiteAe : reference.AE (fun point => density point ≠ ENNReal.top))
    (properlyWeighted : ProperlyWeighted
      (reference.restrict fun point => density point ≠ ENNReal.zero)
      (logSampler.map (fun draw => (draw.1, decodeLog draw.2))
        (Space.pair_measurable (Space.first_measurable space logWeightFirstOrder.space)
          (MeasurableMap.comp decodeLog_measurable
            (Space.second_measurable space logWeightFirstOrder.space)))))
    (weightPosAe : logSampler.AE (fun draw => draw.2 ≠ Sum.inl ()))
    {exactNegEntropy estNegLog : Carrier}
    (entropyCert : HasRealIntegral target (fun point => logIntegral (density point).toReal)
      exactNegEntropy)
    (estCert : HasRealIntegral logSampler (fun draw => neg (realOfLog draw.2)) estNegLog) :
    le exactNegEntropy estNegLog := by
  let pairMap : α × LogWeightTy.denote base → α × NNReal := fun draw => (draw.1, decodeLog draw.2)
  have pairMapMeas : MeasurableMap (Space.product space logWeightFirstOrder.space)
      (Space.product space nonnegativeBorel) pairMap :=
    Space.pair_measurable (Space.first_measurable space logWeightFirstOrder.space)
      (MeasurableMap.comp decodeLog_measurable
        (Space.second_measurable space logWeightFirstOrder.space))
  have decodedPosAe : (logSampler.map pairMap pairMapMeas).AE (fun draw => draw.2 ≠ NNReal.zero) := by
    have posMeas : (Space.product space nonnegativeBorel).Measurable
        (fun draw : α × NNReal => draw.2 ≠ NNReal.zero) :=
      Space.second_measurable space nonnegativeBorel
        (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
    refine (Measure.ae_map_iff pairMap pairMapMeas posMeas).mpr ?_
    exact weightPosAe.mono fun draw hne h0 => hne (by
      have enc := congrArg encodeLog h0
      rw [encodeLog_decodeLog, encodeLog_zero] at enc
      exact enc)
  have decodedCert : HasRealIntegral (logSampler.map pairMap pairMapMeas)
      (fun draw => neg (logIntegral draw.2.toReal)) estNegLog := by
    refine HasRealIntegral.map pairMapMeas ?_ ?_
    · exact MeasurableMap.comp neg_measurable
        (MeasurableMap.comp Logarithm.log_measurable
          (MeasurableMap.comp toReal_measurable
            (finite_weight_measurable (Space.second_measurable space nonnegativeBorel)).measurableMap))
    · exact estCert.congr fun draw => congrArg neg (realOfLog_eq_log_decodeLog draw.2)
  exact strictReciprocal_jensen_neg_log_ge strict densityMeasurable isDensity finiteAe
    properlyWeighted decodedPosAe entropyCert decodedCert

end JensenBridge

section RaviRules

variable {α : Type} {source : Space α} {context : Ctx} {ty latent : Ty}

/-- Strict forward RAVI rule for a mixture `let u ← mixing in component u` with
explicit meta-proposal `metaProposal`: draws `u` from `mixing` and `x` from
`component u`, returns `(x, r(u | x) / (m(u) k(x | u)))`, and proves both
reciprocal weighting and exact marginal law `x ~ let u ← mixing in component u`. -/
@[macro_inline, trust_claim] def raviStrictForward {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    {reference : Kernel source result.space}
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (support : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchStrictReciprocalAnswer source environment result (.bind mixing component) reference
      encoding where
  exhibit := Code.raviForward mixingSampler.exhibit componentSampler.exhibit mixingDensity.exhibit
    componentDensity.exhibit metaDensity.exhibit
  holds := by
    let weak := Estimators.Reciprocal.raviForward mixingSampler componentSampler mixingDensity
      componentDensity metaDensity mixingMeaning componentMeaning metaMeaning support
    obtain ⟨stepI, stepEq⟩ := weak.realization
    refine ⟨weak.target, weak.witness, weak.denotation, ⟨weak.satisfaction, fun parameter => ?_⟩,
      ⟨stepI, stepEq⟩⟩
    obtain ⟨mixingWeight, ⟨mixingDensityI, mixingLaw⟩, mixingAgreement⟩ := mixingDensity.realization
    obtain ⟨componentWeight, ⟨componentDensityI, componentLaw⟩, componentAgreement⟩ :=
      componentDensity.realization
    obtain ⟨metaWeight, ⟨metaDensityI, metaLaw⟩, metaAgreement⟩ := metaDensity.realization
    let mixingS := Exact.Sampler.Law.toKernel latentType mixingSampler
    let componentS := Exact.Sampler.Law.toKernel result componentSampler
    obtain ⟨mixingSamplerI, mixingSamplerKernel⟩ := mixingS.realization
    obtain ⟨mixingExact, _⟩ := mixingS.satisfaction
    obtain ⟨componentSamplerI, componentSamplerKernel⟩ := componentS.realization
    obtain ⟨componentExact, _⟩ := componentS.satisfaction
    obtain ⟨mixingMeasurable, _⟩ := (Core.Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
    obtain ⟨componentMeasurable, _⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
    obtain ⟨metaMeasurable, _⟩ := (Core.Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
    have mixingWeightMeas : MeasurableMap (Space.product source latentType.space) nonnegativeBorel
        mixingWeight := codeWeight_measurable mixingAgreement mixingMeasurable
    have componentWeightMeas : MeasurableMap
        (Space.product (Space.product source latentType.space) result.space) nonnegativeBorel
        componentWeight := codeWeight_measurable componentAgreement componentMeasurable
    have metaWeightMeas : MeasurableMap
        (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
        metaWeight := codeWeight_measurable metaAgreement metaMeasurable
    let programI : FirstOrderInterpretation environment result (.bind mixing component) :=
      mixingMeaning.bind componentMeaning
    let step := raviForwardFirstOrder (environment := environment) (result := result)
      (latentType := latentType) mixingSamplerI componentSamplerI mixingDensityI componentDensityI
      metaDensityI
    have sameStep : stepI.kernel = step.kernel :=
      FirstOrderInterpretation.kernel_congr stepI step rfl
    have componentFinite := componentMeaning.kernel_isSFinite.precomp
      (fun other => (other, encoding.encode parameter))
      (Space.pair_measurable (MeasurableMap.identity latentType.space)
        (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
    have drawMeas : MeasurableMap (Space.product latentType.space result.space)
        (Space.product result.space nonnegativeBorel) (fun pair =>
          (pair.2,
            NNReal.mul (metaWeight ((parameter, pair.2), pair.1))
              (NNReal.div NNReal.one
                (NNReal.mul (mixingWeight (parameter, pair.1))
                  (componentWeight ((parameter, pair.1), pair.2)))))) :=
      Space.pair_measurable (Space.second_measurable latentType.space result.space)
        (weight_mul_measurable
          (MeasurableMap.comp metaWeightMeas
            (MeasurableMap.comp (pairBelow_measurable parameter)
              (Space.swap_measurable latentType.space result.space)))
          (weight_inverse_measurable (weight_mul_measurable
            (MeasurableMap.comp mixingWeightMeas
              (MeasurableMap.comp (Kernel.pair_left_measurable parameter)
                (Space.first_measurable latentType.space result.space)))
            (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter)))))
    have delivered := raviForward_delivers mixingSamplerI componentSamplerI mixingDensityI
      componentDensityI metaDensityI
      (input := encoding.encode parameter)
      (mixing := mixingMeaning.kernel (encoding.encode parameter))
      (component := componentMeaning.kernel.precomp (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter))))
      ((congrArg (fun kernel : Kernel source latentType.space => kernel parameter)
          (mixingSamplerKernel.trans mixingExact)).trans
        (law_target_reading_apply mixingS mixingMeaning parameter))
      (fun draw =>
        (congrArg (fun kernel : Kernel (Space.product source latentType.space) result.space =>
            kernel (parameter, draw)) (componentSamplerKernel.trans componentExact)).trans
          (law_target_reading_apply componentS componentMeaning (parameter, draw)))
      componentFinite
      (fun draw => mixingLaw (parameter, draw))
      (fun draw point => componentLaw ((parameter, draw), point))
      (fun point draw => metaLaw ((parameter, point), draw))
      drawMeas
    have targetAt : familyView source environment result encoding.encode encoding.measurable
        weak.target parameter = programI.kernel (encoding.encode parameter) :=
      law_target_reading_apply weak programI parameter
    rw [← stepEq, Kernel.precomp_apply, sameStep, delivered, Measure.map_comp, targetAt,
      FirstOrderInterpretation.kernel_bind mixingMeaning componentMeaning (encoding.encode parameter)]
    have swapMargin := semiproduct_swap_marginal (mixingMeaning.kernel (encoding.encode parameter))
      (componentMeaning.kernel.precomp (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter))))
      componentFinite
    rw [Measure.map_comp] at swapMargin
    exact swapMargin

/-- `apply_rule`-usable forward RAVI rule returning `ReciprocalSampler` for a
mixture `let u ← mixing in component u` with explicit `metaProposal`. -/
@[macro_inline, trust_claim] def raviForwardRule {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    {reference : Kernel source result.space}
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (support : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchReciprocalAnswer source environment result .prob (.bind mixing component) reference
      encoding :=
  (raviStrictForward metaProposal latentType latentReference mixingSampler componentSampler
    mixingDensity componentDensity metaDensity mixingMeaning componentMeaning metaMeaning
    support).weak

/-- `apply_rule`-usable reverse RAVI rule returning `DensityEstimate` for a
mixture `let u ← mixing in component u` with explicit `metaProposal`. -/
@[macro_inline, trust_claim] def raviReverseRule {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    {reference : Kernel source result.space}
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (metaSampler : Exact.Encoded.SampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) metaProposal
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (support : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchDensityEstimateAnswer source environment result .prob (.bind mixing component) reference
      encoding :=
  Estimators.Reciprocal.raviReverse metaSampler mixingDensity componentDensity metaDensity
    mixingMeaning componentMeaning metaMeaning support

/-- Log-domain strict forward RAVI rule delivering `Unit ⊕ ℝ` reciprocal weights. -/
@[macro_inline, trust_claim] def raviLogStrictForward {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    {reference : Kernel source result.space}
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (support : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchLogStrictReciprocalAnswer source environment result (.bind mixing component) reference
      encoding :=
  logStrictReciprocalOfStrict (raviStrictForward metaProposal latentType latentReference
    mixingSampler componentSampler mixingDensity componentDensity metaDensity mixingMeaning
    componentMeaning metaMeaning support)

/-- Log-domain reverse RAVI rule delivering `Unit ⊕ ℝ` density estimates. -/
@[macro_inline, trust_claim] def raviLogReverseRule {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    {reference : Kernel source result.space}
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (metaSampler : Exact.Encoded.SampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) metaProposal
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (support : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchLogDensityEstimateAnswer source environment result .prob (.bind mixing component)
      reference encoding :=
  logDensityEstimateOfEstimate (raviReverseRule metaProposal latentType latentReference
    metaSampler mixingDensity componentDensity metaDensity mixingMeaning componentMeaning
    metaMeaning support)

/-- Discharge `RaviForwardSupport` from pointwise positivity of the mixing and
component densities on the meta-proposal's support. -/
@[trust_claim] theorem raviForwardSupport_of_code_pointwise
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latentType : FirstOrder latent} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    {metaProposal : (context, ty) ⊢ Prob latent}
    {reference : Kernel source result.space} {latentReference : Kernel source latentType.space}
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (covers : ∀ parameter value latentVal,
      metaDensity.witness (parameter, value) latentVal ≠ ENNReal.zero →
        mixingDensity.witness parameter latentVal ≠ ENNReal.zero ∧
          componentDensity.witness (parameter, latentVal) value ≠ ENNReal.zero) :
    RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target) := by
  obtain ⟨mixingWeight, _, mixingAgreement⟩ := mixingDensity.realization
  obtain ⟨componentWeight, _, componentAgreement⟩ := componentDensity.realization
  obtain ⟨metaWeight, _, metaAgreement⟩ := metaDensity.realization
  obtain ⟨mixingMeas, mixingIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
  obtain ⟨componentMeas, componentIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
  obtain ⟨metaMeas, metaIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
  have mixingWeightMeas : MeasurableMap (Space.product source latentType.space) nonnegativeBorel
      mixingWeight := codeWeight_measurable mixingAgreement mixingMeas
  have componentWeightMeas : MeasurableMap
      (Space.product (Space.product source latentType.space) result.space) nonnegativeBorel
      componentWeight := codeWeight_measurable componentAgreement componentMeas
  have metaWeightMeas : MeasurableMap
      (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
      metaWeight := codeWeight_measurable metaAgreement metaMeas
  refine raviForwardSupport_of_pointwise _ _ _ reference latentReference
    (fun parameter => latentFinite.sfinite.measure parameter)
    (proposalDensity := fun parameter =>
      mixtureDensity (latentReference parameter) (fun other => mixingWeight (parameter, other))
        (fun pair => componentWeight ((parameter, pair.1), pair.2)))
    (metaDensity := fun parameter pair => ENNReal.finite (metaWeight ((parameter, pair.1), pair.2)))
    (jointDensity := fun parameter pair =>
      ENNReal.finite (mixtureJoint (fun other => mixingWeight (parameter, other))
        (fun p => componentWeight ((parameter, p.1), p.2)) pair))
    (fun parameter =>
      Kernel.lintegral_measurable_joint (Kernel.const result.space (latentReference parameter))
        (Kernel.IsSFinite.const result.space (latentFinite.sfinite.measure parameter))
        (finite_weight_measurable (mixtureJoint_measurable
          (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
          (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter)))))
    (fun parameter => finite_weight_measurable
      (MeasurableMap.comp metaWeightMeas (pairBelow_measurable parameter)))
    (fun parameter => finite_weight_measurable (mixtureJoint_measurable
      (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
      (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))))
    (fun parameter => by
      let compK := (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target).precomp
          (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)
      have compFin : Kernel.IsSFinite compK := by
        have compMeaning := law_meaning componentDensity
        have sameK : compK = compMeaning.kernel.precomp
            (fun other => (other, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity latentType.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
          Kernel.ext fun other =>
            law_target_reading_apply componentDensity compMeaning (parameter, other)
        rw [sameK]
        exact compMeaning.kernel_isSFinite.precomp _ _
      have jEq := mixture_joint_eq (referenceFinite.sfinite.measure parameter)
        (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
        (codeDensity_eq mixingAgreement (mixingIsDensity parameter))
        compFin
        (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))
        (fun other => codeDensity_eq componentAgreement (componentIsDensity (parameter, other)))
      have mEq := semiproduct_swap_marginal
        ((familyView source environment latentType encoding.encode encoding.measurable
          mixingDensity.target) parameter) compK compFin
      rw [← mEq, jEq, marginal_withDensity (reference parameter)
        (latentFinite.sfinite.measure parameter)
        (finite_weight_measurable (mixtureJoint_measurable
          (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
          (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))))]
      rfl)
    (fun parameter value => codeDensity_eq metaAgreement (metaIsDensity (parameter, value)))
    (fun parameter compFin =>
      mixture_joint_eq (referenceFinite.sfinite.measure parameter)
        (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
        (codeDensity_eq mixingAgreement (mixingIsDensity parameter))
        compFin
        (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))
        (fun other => codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
    (fun parameter pair _ metaNonzero => by
      rw [metaAgreement (parameter, pair.1) pair.2] at metaNonzero
      obtain ⟨mPos, cPos⟩ := covers parameter pair.1 pair.2 metaNonzero
      rw [← mixingAgreement parameter pair.2] at mPos
      rw [← componentAgreement (parameter, pair.2) pair.1] at cPos
      intro prodZero
      change ENNReal.finite (NNReal.mul (mixingWeight (parameter, pair.2))
        (componentWeight ((parameter, pair.2), pair.1))) = ENNReal.zero at prodZero
      rw [← ENNReal.finite_mul_finite] at prodZero
      exact (ENNReal.mul_eq_zero_iff.mp prodZero).elim mPos cPos)

/-- Discharge `RaviReverseSupport` from pointwise coverage of the joint density
support by the meta-proposal density. -/
@[trust_claim] theorem raviReverseSupport_of_code_pointwise
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latentType : FirstOrder latent} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    {metaProposal : (context, ty) ⊢ Prob latent}
    {reference : Kernel source result.space} {latentReference : Kernel source latentType.space}
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (covers : ∀ parameter value latentVal,
      mixingDensity.witness parameter latentVal ≠ ENNReal.zero →
        componentDensity.witness (parameter, latentVal) value ≠ ENNReal.zero →
          metaDensity.witness (parameter, value) latentVal ≠ ENNReal.zero) :
    RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target) := by
  obtain ⟨mixingWeight, _, mixingAgreement⟩ := mixingDensity.realization
  obtain ⟨componentWeight, _, componentAgreement⟩ := componentDensity.realization
  obtain ⟨metaWeight, _, metaAgreement⟩ := metaDensity.realization
  obtain ⟨mixingMeas, mixingIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
  obtain ⟨componentMeas, componentIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
  obtain ⟨metaMeas, metaIsDensity⟩ :=
    (Core.Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
  have mixingWeightMeas : MeasurableMap (Space.product source latentType.space) nonnegativeBorel
      mixingWeight := codeWeight_measurable mixingAgreement mixingMeas
  have componentWeightMeas : MeasurableMap
      (Space.product (Space.product source latentType.space) result.space) nonnegativeBorel
      componentWeight := codeWeight_measurable componentAgreement componentMeas
  have metaWeightMeas : MeasurableMap
      (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
      metaWeight := codeWeight_measurable metaAgreement metaMeas
  refine raviReverseSupport_of_pointwise _ _ _ reference latentReference
    (fun parameter => latentFinite.sfinite.measure parameter)
    (proposalDensity := fun parameter =>
      mixtureDensity (latentReference parameter) (fun other => mixingWeight (parameter, other))
        (fun pair => componentWeight ((parameter, pair.1), pair.2)))
    (metaDensity := fun parameter pair => ENNReal.finite (metaWeight ((parameter, pair.1), pair.2)))
    (jointDensity := fun parameter pair =>
      ENNReal.finite (mixtureJoint (fun other => mixingWeight (parameter, other))
        (fun p => componentWeight ((parameter, p.1), p.2)) pair))
    (fun parameter =>
      Kernel.lintegral_measurable_joint (Kernel.const result.space (latentReference parameter))
        (Kernel.IsSFinite.const result.space (latentFinite.sfinite.measure parameter))
        (finite_weight_measurable (mixtureJoint_measurable
          (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
          (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter)))))
    (fun parameter => finite_weight_measurable
      (MeasurableMap.comp metaWeightMeas (pairBelow_measurable parameter)))
    (fun parameter => finite_weight_measurable (mixtureJoint_measurable
      (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
      (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))))
    (fun parameter => by
      let compK := (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target).precomp
          (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)
      have compFin : Kernel.IsSFinite compK := by
        have compMeaning := law_meaning componentDensity
        have sameK : compK = compMeaning.kernel.precomp
            (fun other => (other, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity latentType.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
          Kernel.ext fun other =>
            law_target_reading_apply componentDensity compMeaning (parameter, other)
        rw [sameK]
        exact compMeaning.kernel_isSFinite.precomp _ _
      have jEq := mixture_joint_eq (referenceFinite.sfinite.measure parameter)
        (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
        (codeDensity_eq mixingAgreement (mixingIsDensity parameter))
        compFin
        (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))
        (fun other => codeDensity_eq componentAgreement (componentIsDensity (parameter, other)))
      have mEq := semiproduct_swap_marginal
        ((familyView source environment latentType encoding.encode encoding.measurable
          mixingDensity.target) parameter) compK compFin
      rw [← mEq, jEq, marginal_withDensity (reference parameter)
        (latentFinite.sfinite.measure parameter)
        (finite_weight_measurable (mixtureJoint_measurable
          (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
          (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))))]
      rfl)
    (fun parameter value => codeDensity_eq metaAgreement (metaIsDensity (parameter, value)))
    (fun parameter compFin =>
      mixture_joint_eq (referenceFinite.sfinite.measure parameter)
        (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeas (Kernel.pair_left_measurable parameter))
        (codeDensity_eq mixingAgreement (mixingIsDensity parameter))
        compFin
        (MeasurableMap.comp componentWeightMeas (pairBelow_measurable parameter))
        (fun other => codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
    (fun parameter pair jointNonzero => by
      have mPos : mixingDensity.witness parameter pair.2 ≠ ENNReal.zero := by
        intro hz
        rw [← mixingAgreement parameter pair.2] at hz
        apply jointNonzero
        show ENNReal.finite (NNReal.mul (mixingWeight (parameter, pair.2))
          (componentWeight ((parameter, pair.2), pair.1))) = ENNReal.zero
        rw [← ENNReal.finite_mul_finite, hz, ENNReal.zero_mul]
      have cPos : componentDensity.witness (parameter, pair.2) pair.1 ≠ ENNReal.zero := by
        intro hz
        rw [← componentAgreement (parameter, pair.2) pair.1] at hz
        apply jointNonzero
        show ENNReal.finite (NNReal.mul (mixingWeight (parameter, pair.2))
          (componentWeight ((parameter, pair.2), pair.1))) = ENNReal.zero
        rw [← ENNReal.finite_mul_finite, hz, ENNReal.mul_zero]
      rw [metaAgreement (parameter, pair.1) pair.2]
      exact covers parameter pair.1 pair.2 mPos cPos)

end RaviRules

end RePPL.Inference.Weighted.LogEstimate

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
