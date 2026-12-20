module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Inference.Core.Bounds
public import RePPL.Inference.Exact.Forms.Bounds
public import RePPL.Inference.Density.Bounds
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.Weighted.LogEstimate
public import RePPL.Inference.Weighted.Moment
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

open Syntax.Core Syntax.Type Syntax.Binding

/-- Add two `Unit ⊕ ℝ` extended log-weights in λCh, propagating `inl ()` if
either operand is `inl ()`. -/
def Syntax.Core.Code.addExtLog {context : Ctx}
    (left right : Val context LogWeightTy) : Val context LogWeightTy :=
  RePPL.Inference.Density.Log.logAddVal left right

/-- Executable λCh single-draw ELBO program on a weighted sampler: draws
`(x, w)` and returns `Unit ⊕ ℝ` (`inl ()` for `w = 0`, `inr (log w)` for
`w > 0`), never clipping zero weights. -/
def Syntax.Core.Code.elboDraw {context : Ctx} {ty : Ty}
    (weighted : context ⊢ Prob (ty × ℝ≥0)) : context ⊢ Prob LogWeightTy :=
  ch% do
    let sample ← weighted
    return Code.logOfNonneg sample.2

/-- Executable λCh single-draw AIDE KL upper-bound program from a strict
reciprocal sampler `pRecip` for `P` and an unbiased density estimator `qEst`
for `Q`: draws `(z, r̂) ~ pRecip`, evaluates `q̂ ~ qEst(z)`, and returns
`(-log r̂) + (-log q̂)` in `Unit ⊕ ℝ` (`inl ()` on zero `r̂` or zero `q̂`). -/
def Syntax.Core.Code.aideKLDraw {context : Ctx} {ty : Ty}
    (pRecip : context ⊢ Prob (ty × ℝ≥0))
    (qEst : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob LogWeightTy :=
  ch% do
    let sample ← pRecip
    let point ← pure sample.1
    let density ← qEst point
    return Code.addExtLog (Code.negLogOfNonneg sample.2) (Code.negLogOfNonneg density)

/-- Executable λCh single-draw AIDE KL upper-bound program directly in `Unit ⊕ ℝ`
log space from a log-domain strict reciprocal sampler `pLogRecip` and a
log-domain unbiased density estimator `qLogEst`. -/
def Syntax.Core.Code.aideLogKLDraw {context : Ctx} {ty : Ty}
    (pLogRecip : context ⊢ Prob (ty × LogWeightTy))
    (qLogEst : (context, ty) ⊢ Prob LogWeightTy) : context ⊢ Prob LogWeightTy :=
  ch% do
    let sample ← pLogRecip
    let point ← pure sample.1
    let logDensity ← qLogEst point
    return Code.addExtLog (Code.negateLog sample.2) (Code.negateLog logDensity)

/-- Executable λCh single-draw AIDE Jeffreys upper-bound program: independently
runs forward `aideKLDraw pRecip qEst` and reverse `aideKLDraw qRecip pEst` and
returns their `Unit ⊕ ℝ` sum. -/
def Syntax.Core.Code.aideJeffreysDraw {context : Ctx} {ty : Ty}
    (pRecip qRecip : context ⊢ Prob (ty × ℝ≥0))
    (qEst pEst : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob LogWeightTy :=
  let reverseDraw := Code.aideKLDraw qRecip pEst
  ch% do
    let forward ← Code.aideKLDraw pRecip qEst
    let backward ← reverseDraw
    return Code.addExtLog forward backward

/-- Executable λCh single-draw Stochastic SDOS upper-bound program for
prior-predictive expected Jeffreys divergence against a joint law `(z, x)` with
exact unnormalized log-joint `logJoint(z, x)`, using a strict reciprocal sampler
`qRecip(x)` and unbiased density estimator `qEst(z, x)` for the conditional
proposal `Q(z | x)`. Cancels `log Z(x)` identically on the shared `x`. -/
def Syntax.Core.Code.stochasticSDOSDraw {context : Ctx} {latent obs : Ty}
    (joint : context ⊢ Prob (latent × obs))
    (logJoint : Val (latent :: obs :: context) (.real .all))
    (qRecip : Code (obs :: context) .prob (.product latent (.real .nonneg)))
    (qEst : Code (latent :: obs :: context) .prob (.real .nonneg)) :
    context ⊢ Prob LogWeightTy :=
  ch% do
    let sample ← joint
    let observed ← pure sample.2
    let actual ← pure sample.1
    let estimate ← qEst observed actual
    let proposed ← qRecip observed
    return Code.addExtLog
      (some (logJoint observed actual - logJoint observed proposed.1))
      (Code.addExtLog (Code.negLogOfNonneg estimate) (Code.negLogOfNonneg proposed.2))

@[trust_claim] theorem Syntax.Core.Code.addExtLog_pure {context : Ctx}
    {left right : Val context LogWeightTy}
    (leftPure : Pure left) (rightPure : Pure right) :
    Pure (Code.addExtLog left right) :=
  RePPL.Inference.Density.Log.logAddVal_pure leftPure rightPure

end RePPL.Ch

namespace RePPL.Inference.Weighted.Bounds

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Requests
open RePPL.Inference.Exact.Encoded
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Weighted.Answer
open RePPL.Inference.Weighted.Estimate
open RePPL.Inference.Weighted.LogEstimate
open RePPL.Inference.Weighted.Moment
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section AddExtLogSemantics

/-- Add two Church `Unit ⊕ ℝ` values, propagating `inl ()` if either operand is
`inl ()`. -/
def addExtLogValue : LogWeightTy.denote base → LogWeightTy.denote base → LogWeightTy.denote base
  | .inl (), _ => .inl ()
  | _, .inl () => .inl ()
  | .inr a, .inr b => .inr ⟨Dedekind.add a.val b.val, trivial⟩

@[trust_claim] theorem extSumToCarrier_addExtLogValue (x y : LogWeightTy.denote base) :
    extSumToCarrier (addExtLogValue x y) =
      addSum (extSumToCarrier x) (extSumToCarrier y) := by
  cases x with
  | inl u => cases u; rfl
  | inr a =>
      cases y with
      | inl u => cases u; rfl
      | inr b => rfl

@[trust_claim] theorem extSumToCarrier_encodeLog_eq_inl_iff (w : NNReal) :
    extSumToCarrier (encodeLog w) = .inl () ↔ w = NNReal.zero := by
  rw [← encodeLog_eq_inl_iff w]
  cases encodeLog w with
  | inl u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | inr v => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

@[trust_claim] theorem sumPayload_extSumToCarrier_encodeLog (w : NNReal) :
    sumPayload (extSumToCarrier (encodeLog w)) = logIntegral w.toReal := by
  have eqReal : sumPayload (extSumToCarrier (encodeLog w)) = realOfLog (encodeLog w) := by
    cases encodeLog w with
    | inl u => cases u; rfl
    | inr v => rfl
  exact eqReal.trans (realOfLog_encodeLog w)

@[trust_claim] theorem sumPayload_extSumToCarrier_negEncodeLog (w : NNReal) :
    sumPayload (extSumToCarrier (negateLogValue (encodeLog w))) =
      Dedekind.neg (logIntegral w.toReal) := by
  have eqReal : sumPayload (extSumToCarrier (negateLogValue (encodeLog w))) =
      realOfLog (negateLogValue (encodeLog w)) := by
    cases negateLogValue (encodeLog w) with
    | inl u => cases u; rfl
    | inr v => rfl
  exact eqReal.trans (realOfLog_negate_encodeLog w)

@[trust_claim] theorem addExtLog_eval {context : Ctx}
    {left right : Val context LogWeightTy}
    (leftPure : Pure left) (rightPure : Pure right) (env : Env base context) :
    (Code.addExtLog left right).eval base (Code.addExtLog_pure leftPure rightPure) env =
      addExtLogValue (left.eval base leftPure env) (right.eval base rightPure env) := by
  have hpure := Code.addExtLog_pure leftPure rightPure
  revert hpure
  unfold Code.addExtLog RePPL.Inference.Density.Log.logAddVal
  intro hpure
  simp only [phrase_eval, Phrase.weaken]
  cases hL : left.eval base leftPure env with
  | inl u =>
      cases u
      rfl
  | inr a =>
      have rightWeakEval :
          (right.rename (Renaming.weaken (.real .all))).eval base
              ((Phrase.admitted_rename _ _).trans rightPure) (a, env) =
            right.eval base rightPure env := by
        rw [Phrase.eval_rename]
        simp only [JDen.comap, Renaming.eval_weaken]
      simp only [rightWeakEval]
      cases right.eval base rightPure env with
      | inl u => cases u; rfl
      | inr b => simp only [Var.get, addExtLogValue]; rfl

@[trust_claim] theorem addExtLogValue_measurable :
    MeasurableMap (Space.product logWeightFirstOrder.space logWeightFirstOrder.space)
      logWeightFirstOrder.space (fun pair => addExtLogValue pair.1 pair.2) := by
  intro E hE
  obtain ⟨hInl, hInr⟩ := (Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) E).mp hE
  have inlA : (Space.product logWeightFirstOrder.space logWeightFirstOrder.space).Measurable
      (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
        pair.1 = .inl () ∨ pair.2 = .inl ()) := by
    have m1 : logWeightFirstOrder.space.Measurable (fun x : LogWeightTy.denote base => x = .inl ()) := by
      refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
      have hEmp : Set.preimage (Sum.inr : base.Refined .all → LogWeightTy.denote base)
          (fun x => x = .inl ()) = Set.empty :=
        Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
      exact hEmp ▸ (realSpace .all).empty
    exact (Space.product _ _).union (Space.first_measurable _ _ m1) (Space.second_measurable _ _ m1)
  have bothInr : (Space.product logWeightFirstOrder.space logWeightFirstOrder.space).Measurable
      (Set.inter
        (Set.complement (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
          pair.1 = .inl () ∨ pair.2 = .inl ()))
        (Set.preimage
          (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
            (⟨Dedekind.add (realOfLog pair.1) (realOfLog pair.2), trivial⟩ : base.Refined .all))
          (Set.preimage Sum.inr E))) := by
    have addRealM : MeasurableMap (Space.product logWeightFirstOrder.space logWeightFirstOrder.space)
        borel (fun pair => Dedekind.add (realOfLog pair.1) (realOfLog pair.2)) :=
      measurable_add
        (MeasurableMap.comp realOfLog_measurable (Space.first_measurable _ _))
        (MeasurableMap.comp realOfLog_measurable (Space.second_measurable _ _))
    have toRefinedM : MeasurableMap (Space.product logWeightFirstOrder.space logWeightFirstOrder.space)
        (realSpace .all)
        (fun pair => (⟨Dedekind.add (realOfLog pair.1) (realOfLog pair.2), trivial⟩ : base.Refined .all)) := by
      intro S hS
      obtain ⟨B, hB, rfl⟩ := (Space.comap_measurable_iff Subtype.val borel S).mp hS
      exact addRealM hB
    exact (Space.product _ _).inter ((Space.product _ _).complement inlA) (toRefinedM hInr)
  classical
  by_cases hU : E (.inl ())
  · have splitPre : Set.preimage (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
          addExtLogValue pair.1 pair.2) E =
        Set.union
          (fun pair => pair.1 = .inl () ∨ pair.2 = .inl ())
          (Set.inter
            (Set.complement (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
              pair.1 = .inl () ∨ pair.2 = .inl ()))
            (Set.preimage
              (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
                (⟨Dedekind.add (realOfLog pair.1) (realOfLog pair.2), trivial⟩ : base.Refined .all))
              (Set.preimage Sum.inr E))) := by
      refine Set.ext fun ⟨x, y⟩ => ?_
      cases x with
      | inl u =>
          cases u
          simp [Set.preimage, Set.union, addExtLogValue, hU]
      | inr a =>
          cases y with
          | inl u =>
              cases u
              simp [Set.preimage, Set.union, addExtLogValue, hU]
          | inr b =>
              simp [Set.preimage, Set.union, Set.inter, Set.complement, addExtLogValue, realOfLog]
    rw [splitPre]
    exact (Space.product _ _).union inlA bothInr
  · have splitPre : Set.preimage (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
          addExtLogValue pair.1 pair.2) E =
        Set.inter
          (Set.complement (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
            pair.1 = .inl () ∨ pair.2 = .inl ()))
          (Set.preimage
            (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
              (⟨Dedekind.add (realOfLog pair.1) (realOfLog pair.2), trivial⟩ : base.Refined .all))
            (Set.preimage Sum.inr E)) := by
      refine Set.ext fun ⟨x, y⟩ => ?_
      cases x with
      | inl u =>
          cases u
          simp [Set.preimage, Set.inter, Set.complement, addExtLogValue, hU]
      | inr a =>
          cases y with
          | inl u =>
              cases u
              simp [Set.preimage, Set.inter, Set.complement, addExtLogValue, hU]
          | inr b =>
              simp [Set.preimage, Set.inter, Set.complement, addExtLogValue, realOfLog]
    rw [splitPre]
    exact bothInr

end AddExtLogSemantics

section FirstOrderInterpretations

variable {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

private theorem elboRet_pure (total : ty.total = true) :
    Pure (Code.logOfNonneg (.projectSecond (.var .head)) :
      Val (.product ty (.real .nonneg) :: context) LogWeightTy) :=
  Code.logOfNonneg_pure (by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, total])

/-- First-order reading of `Code.elboDraw`. -/
@[trust_claim] theorem elboDrawFirstOrder {weighted : context ⊢ Prob (ty × ℝ≥0)}
    (weightedMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) weighted) :
    FirstOrderInterpretation environment logWeightFirstOrder (Code.elboDraw weighted) :=
  weightedMeaning.bind (FirstOrderInterpretation.ret (elboRet_pure result.total))

/-- Kernel law of `Code.elboDraw`: push the weighted draws forward through
`encodeLog ∘ Prod.snd`. -/
@[trust_claim] theorem elboDraw_delivers {weighted : context ⊢ Prob (ty × ℝ≥0)}
    (weightedMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) weighted)
    (env : Env base context) :
    (elboDrawFirstOrder (result := result) weightedMeaning).kernel env =
      (weightedMeaning.kernel env).map (fun draw => encodeLog draw.2)
        (MeasurableMap.comp encodeLog_measurable
          (Space.second_measurable result.space nonnegativeBorel)) := by
  let retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      logWeightFirstOrder (.ret (Code.logOfNonneg (.projectSecond (.var .head)))) :=
    FirstOrderInterpretation.ret (elboRet_pure result.total)
  refine (FirstOrderInterpretation.kernel_bind weightedMeaning retI env).trans ?_
  refine (congrArg (Measure.bind (weightedMeaning.kernel env))
      (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (elboRet_pure result.total) retI (draw, env)).trans ?_
  have sndPure : Pure (.projectSecond (.var .head) :
      Val (.product ty (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, result.total]
  exact congrArg (Measure.dirac logWeightFirstOrder.space)
    ((logOfNonneg_eval sndPure (draw, env)).trans (by simp only [phrase_eval, Var.get]))

private theorem aideKLRet_pure (total : ty.total = true) :
    Pure (Code.addExtLog
      (Code.negLogOfNonneg (.projectSecond (.var (.tail (.tail .head)))))
      (Code.negLogOfNonneg (.var .head)) :
      Val (.real .nonneg :: ty :: .product ty (.real .nonneg) :: context) LogWeightTy) :=
  Code.addExtLog_pure
    (Code.negLogOfNonneg_pure (by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, Ty.total, total]))
    (Code.negLogOfNonneg_pure rfl)

private theorem projFstHead_pure (total : ty.total = true) :
    Pure (.projectFirst (.var .head) : Val (.product ty (.real .nonneg) :: context) ty) := by
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, total]

/-- First-order reading of `Code.aideKLDraw`. -/
@[trust_claim] theorem aideKLDrawFirstOrder
    {pRecip : context ⊢ Prob (ty × ℝ≥0)} {qEst : (context, ty) ⊢ Prob ℝ≥0}
    (pRecipMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) pRecip)
    (qEstMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) qEst) :
    FirstOrderInterpretation environment logWeightFirstOrder (Code.aideKLDraw pRecip qEst) :=
  pRecipMeaning.bind
    ((FirstOrderInterpretation.ret (o := result) (projFstHead_pure result.total)).bind
      ((qEstMeaning.rename (Renaming.lift (Renaming.weaken (.product ty (.real .nonneg))))
        (FirstOrderContext.cons result
          (FirstOrderContext.cons (.product result (.real .nonneg)) environment))).bind
        (FirstOrderInterpretation.ret (aideKLRet_pure result.total))))

/-- Kernel law of `Code.aideKLDraw`: draw `(z, r̂) ~ pRecip`, draw
`q̂ ~ qEst(z)`, and return `addExtLogValue (-log r̂) (-log q̂)`. -/
@[trust_claim] theorem aideKLDraw_delivers
    {pRecip : context ⊢ Prob (ty × ℝ≥0)} {qEst : (context, ty) ⊢ Prob ℝ≥0}
    (pRecipMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) pRecip)
    (qEstMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) qEst)
    (env : Env base context) :
    let qAtDraw : Kernel (Space.product result.space nonnegativeBorel) nonnegativeBorel :=
      qEstMeaning.kernel.precomp (fun draw => (draw.1, env))
        (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
          (MeasurableMap.constant _ environment.space env))
    (aideKLDrawFirstOrder (result := result) pRecipMeaning qEstMeaning).kernel env =
      ((pRecipMeaning.kernel env).semiproduct qAtDraw
          (Kernel.IsSFinite.ofMarkov fun draw => qEstMeaning.kernel_isProbability (draw.1, env))).map
        (fun triple => addExtLogValue
          (negateLogValue (encodeLog triple.1.2))
          (negateLogValue (encodeLog triple.2)))
        (MeasurableMap.comp addExtLogValue_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
              (MeasurableMap.comp (Space.second_measurable result.space nonnegativeBorel)
                (Space.first_measurable _ nonnegativeBorel)))
            (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
              (Space.second_measurable _ nonnegativeBorel)))) := by
  intro qAtDraw
  let renQ : FirstOrderInterpretation
      (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result (.real .nonneg)) environment))
      (.real .nonneg)
      (qEst.rename (Renaming.lift (Renaming.weaken (.product ty (.real .nonneg))))) :=
    qEstMeaning.rename (Renaming.lift (Renaming.weaken (.product ty (.real .nonneg))))
      (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result (.real .nonneg)) environment))
  let retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons result
          (FirstOrderContext.cons (.product result (.real .nonneg)) environment)))
      logWeightFirstOrder
      (.ret (Code.addExtLog
        (Code.negLogOfNonneg (.projectSecond (.var (.tail (.tail .head)))))
        (Code.negLogOfNonneg (.var .head)))) :=
    FirstOrderInterpretation.ret (aideKLRet_pure result.total)
  let inner2 := renQ.bind retI
  let inner1 : FirstOrderInterpretation
      (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      logWeightFirstOrder
      (.bind (.ret (.projectFirst (.var .head)))
        (.bind (qEst.rename (Renaming.lift (Renaming.weaken (.product ty (.real .nonneg)))))
          (.ret (Code.addExtLog
            (Code.negLogOfNonneg (.projectSecond (.var (.tail (.tail .head)))))
            (Code.negLogOfNonneg (.var .head)))))) :=
    (FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (o := result) (projFstHead_pure result.total)).bind inner2
  refine (FirstOrderInterpretation.kernel_bind pRecipMeaning inner1 env).trans ?_
  apply Measure.ext
  intro E hE
  have mapM : MeasurableMap
      (Space.product (Space.product result.space nonnegativeBorel) nonnegativeBorel)
      logWeightFirstOrder.space
      (fun triple => addExtLogValue (negateLogValue (encodeLog triple.1.2))
        (negateLogValue (encodeLog triple.2))) :=
    MeasurableMap.comp addExtLogValue_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
          (MeasurableMap.comp (Space.second_measurable result.space nonnegativeBorel)
            (Space.first_measurable _ nonnegativeBorel)))
        (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
          (Space.second_measurable _ nonnegativeBorel)))
  have rhsEq : ((pRecipMeaning.kernel env).semiproduct qAtDraw
        (Kernel.IsSFinite.ofMarkov fun draw => qEstMeaning.kernel_isProbability (draw.1, env)))
        (Set.preimage
          (fun triple => addExtLogValue (negateLogValue (encodeLog triple.1.2))
            (negateLogValue (encodeLog triple.2))) E) =
      lintegral (pRecipMeaning.kernel env) (fun draw =>
        qAtDraw draw (Set.preimage (fun qHat => (draw, qHat))
          (Set.preimage
            (fun triple => addExtLogValue (negateLogValue (encodeLog triple.1.2))
              (negateLogValue (encodeLog triple.2))) E))) :=
    Measure.semiproduct_apply _ _ _ (mapM hE)
  rw [Measure.bind_apply _ _ hE, Measure.map_apply _ _ _ hE, rhsEq]
  apply lintegral_congr
  intro draw
  rw [Kernel.precomp_apply]
  have step1 : inner1.kernel (draw, env) = inner2.kernel (draw.1, draw, env) := by
    refine (FirstOrderInterpretation.kernel_ret_bind result (projFstHead_pure result.total)
        inner1 inner2 (draw, env)).trans ?_
    simp only [phrase_eval, Var.get]
  rw [step1]
  have step2 : inner2.kernel (draw.1, draw, env) =
      (qAtDraw draw).map
        (fun qHat => addExtLogValue
          (negateLogValue (encodeLog draw.2))
          (negateLogValue (encodeLog qHat)))
        (MeasurableMap.comp addExtLogValue_measurable
          (Space.pair_measurable
            (MeasurableMap.constant nonnegativeBorel logWeightFirstOrder.space
              (negateLogValue (encodeLog draw.2)))
            (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable))) := by
    refine (FirstOrderInterpretation.kernel_bind renQ retI (draw.1, draw, env)).trans ?_
    have renEq : renQ.kernel (draw.1, draw, env) = qAtDraw draw := by
      refine (FirstOrderInterpretation.kernel_rename_apply renQ qEstMeaning (draw.1, draw, env)).trans ?_
      change qEstMeaning.kernel _ = qEstMeaning.kernel (draw.1, env)
      exact congrArg qEstMeaning.kernel
        ((Renaming.eval_lift base (Renaming.weaken (.product ty (.real .nonneg))) draw.1 (draw, env)).trans
          (congrArg (Prod.mk draw.1) (Renaming.eval_weaken base draw env)))
    rw [renEq]
    refine (congrArg (Measure.bind (qAtDraw draw)) (Kernel.ext fun qHat => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_ret_eval (aideKLRet_pure result.total) retI
        (qHat, draw.1, draw, env)).trans ?_
    have p1 : Pure (.projectSecond (.var (.tail (.tail .head))) :
        Val (.real .nonneg :: ty :: .product ty (.real .nonneg) :: context) (.real .nonneg)) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, Ty.total, result.total]
    rw [addExtLog_eval (Code.negLogOfNonneg_pure p1) (Code.negLogOfNonneg_pure rfl),
      negLogOfNonneg_eval p1, negLogOfNonneg_eval rfl]
    simp only [phrase_eval, Var.get]
  rw [step2, Measure.map_apply _ _ _ hE]
  rfl

end FirstOrderInterpretations

section CertifiedWeightedBounds

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- Extract the weighted sampler kernel witness from a `ChurchWeightedSamplerAnswer`. -/
noncomputable abbrev weightedSamplerWitness {grade : Grade} {target : Code context grade ty}
    (sampler : ChurchWeightedSamplerAnswer source environment result
      encoding.encode encoding.measurable target) :
    Kernel source (Space.product result.space nonnegativeBorel) :=
  sampler.witness

/-- Extract the strict-reciprocal kernel witness from a `ChurchStrictReciprocalAnswer`. -/
noncomputable abbrev strictReciprocalWitness {pProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pRecip : ChurchStrictReciprocalAnswer source environment result pProg reference encoding) :
    Kernel source (Space.product result.space nonnegativeBorel) :=
  pRecip.witness

/-- Unconditional `Unit ⊕ ℝ` ELBO `lowerBoundExt` on `logMass` from any
`ChurchWeightedSamplerAnswer`: zero weights map to `inl ()` (`-∞`), which
trivially lower-bounds `log Z` whenever zero weights occur with positive
probability, and finite integrable log-weights lower-bound `log Z` via Jensen. -/
@[trust_claim] theorem weighted_elbo_lowerBoundExt
    {grade : Grade} {target : Code context grade ty}
    (targetMeaning : FirstOrderInterpretation environment result target)
    (sampler : ChurchWeightedSamplerAnswer source environment result
      encoding.encode encoding.measurable target)
    (targetMassPos : ∀ parameter,
      ∃ Z : NNReal, Z ≠ NNReal.zero ∧
        targetMeaning.kernel (encoding.encode parameter) Set.univ = ENNReal.finite Z)
    (integrableWhenPos : ∀ parameter,
      (weightedSamplerWitness sampler parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
        ∃ m, HasRealIntegral (weightedSamplerWitness sampler parameter)
          (fun draw => logIntegral draw.2.toReal) m) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.elboDraw sampler.exhibit),
      lowerBoundExt
        (fun parameter => logMass (targetMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ := by
  obtain ⟨weightedMeaning, weightedEq⟩ := sampler.realization
  refine ⟨elboDrawFirstOrder (result := result) weightedMeaning, ?_⟩
  intro parameter
  have pw : ProperlyWeighted (targetMeaning.kernel (encoding.encode parameter))
      (weightedSamplerWitness sampler parameter) := by
    have satAt := sampler.satisfaction parameter
    rw [law_target_reading_apply sampler targetMeaning parameter] at satAt
    exact satAt
  have drawEq : (elboDrawFirstOrder (result := result) weightedMeaning).kernel (encoding.encode parameter) =
      (weightedSamplerWitness sampler parameter).map (fun draw => encodeLog draw.2)
        (MeasurableMap.comp encodeLog_measurable
          (Space.second_measurable result.space nonnegativeBorel)) := by
    unfold weightedSamplerWitness
    rw [elboDraw_delivers (result := result) weightedMeaning (encoding.encode parameter), ← weightedEq]
    rfl
  change ∃ mean : EReal,
    LowerExtendedIntegral ((elboDrawFirstOrder (result := result) weightedMeaning).kernel (encoding.encode parameter))
      extSumToCarrier mean ∧
    EReal.le mean (logMass (targetMeaning.kernel (encoding.encode parameter)))
  rw [drawEq]
  have inlMeas : logWeightFirstOrder.space.Measurable (fun v => extSumToCarrier v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage
        (Sum.inr : base.Refined .all → (Ty.sum .unit (.real .all)).denote base)
        (fun v => extSumToCarrier v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ (realSpace .all).empty
  have preInl : Set.preimage (fun draw : ty.denote base × NNReal => encodeLog draw.2)
      (fun v => extSumToCarrier v = .inl ()) = fun draw => draw.2 = NNReal.zero :=
    Set.ext fun draw => extSumToCarrier_encodeLog_eq_inl_iff draw.2
  by_cases hZeroPos : (weightedSamplerWitness sampler parameter) (fun draw => draw.2 = NNReal.zero) ≠ ENNReal.zero
  · refine ⟨EReal.bot, ?_, True.intro⟩
    refine Or.inl ⟨?_, rfl⟩
    rw [Measure.map_apply _ _ _ inlMeas, preInl]
    exact hZeroPos
  · have hZeroNull : (weightedSamplerWitness sampler parameter) (fun draw => draw.2 = NNReal.zero) = ENNReal.zero :=
      Classical.byContradiction hZeroPos
    have wPosAE : (weightedSamplerWitness sampler parameter).AE (fun draw => draw.2 ≠ NNReal.zero) :=
      Measure.NullSet.mono hZeroNull fun _ h => Classical.byContradiction h
    obtain ⟨Z, ZNeZero, massEq⟩ := targetMassPos parameter
    obtain ⟨m, mInt⟩ := integrableWhenPos parameter wPosAE
    refine ⟨EReal.ofReal m, Or.inr ⟨?_, m, ?_, rfl⟩, ?_⟩
    · refine (Measure.ae_map_iff _ _ (logWeightFirstOrder.space.complement inlMeas)).mpr ?_
      exact wPosAE.mono fun draw hne hInl => hne ((extSumToCarrier_encodeLog_eq_inl_iff draw.2).mp hInl)
    · have payloadMeas : MeasurableMap logWeightFirstOrder.space borel
          (fun v => sumPayload (extSumToCarrier v)) := by
        have eqReal : (fun v => sumPayload (extSumToCarrier v)) = realOfLog := by
          funext v
          cases v with
          | inl u => cases u; rfl
          | inr r => rfl
        rw [eqReal]
        exact fun {set} h => realOfLog_measurable h
      exact HasRealIntegral.map _ payloadMeas
        (mInt.congr fun draw => (sumPayload_extSumToCarrier_encodeLog draw.2).symm)
    · unfold logMass
      rw [massEq, erealLogENNReal_finite_pos ZNeZero]
      exact EReal.elbo_le_logMass_of_properlyWeighted pw ZNeZero massEq wPosAE mInt

/-- Certified AIDE `upperBoundExt` on `KL(P ‖ Q)` realized directly by the
executable λCh program `Code.aideKLDraw pRecip.exhibit qEst.exhibit`:
automatically witnesses `+∞` (`inl ()` with positive probability) on any missing
support `¬ AC P Q` or zero weight draw, and yields a finite certified upper
bound when support matches and log-weights are integrable. -/
@[trust_claim] theorem aide_kl_upperBoundExt_of_answers
    {pProg qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pMeaning : FirstOrderInterpretation environment result pProg)
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (pRecip : ChurchStrictReciprocalAnswer source environment result pProg reference encoding)
    (qEst : ChurchDensityEstimateAnswer source environment result .prob qProg reference encoding)
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (pMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        (qEst.witness.precomp (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter)))
    (integrableWhenPos : ∀ parameter,
      Measure.AbsolutelyContinuous (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness pRecip parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
      ((pMeaning.kernel (encoding.encode parameter)).semiproduct
        (qEst.witness.precomp (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral (strictReciprocalWitness pRecip parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((pMeaning.kernel (encoding.encode parameter)).semiproduct
            (qEst.witness.precomp (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideKLDraw pRecip.exhibit qEst.exhibit),
      upperBoundExt
        (fun parameter => klEReal (pMeaning.kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ := by
  obtain ⟨pRecipMeaning, pRecipEq⟩ := pRecip.realization
  obtain ⟨qEstMeaning, qEstEq⟩ := qEst.realization
  refine ⟨aideKLDrawFirstOrder (result := result) pRecipMeaning qEstMeaning, ?_⟩
  intro parameter
  have strictAt : StrictReciprocal (reference parameter)
      (pMeaning.kernel (encoding.encode parameter)) (strictReciprocalWitness pRecip parameter) := by
    have sat := strictReciprocal_section ((Core.Request.pullback_sat _ _ _ _).mp pRecip.satisfaction)
      parameter
    rwa [law_target_reading_apply pRecip pMeaning parameter] at sat
  let qAtDraw : Kernel (Space.product result.space nonnegativeBorel) nonnegativeBorel :=
    qEst.witness.precomp (fun draw => (parameter, draw.1))
      (Space.pair_measurable (MeasurableMap.constant _ source parameter)
        (Space.first_measurable result.space nonnegativeBorel))
  have qAtDrawEq : qEstMeaning.kernel.precomp
        (fun draw : ty.denote base × NNReal => (draw.1, encoding.encode parameter))
        (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter))) = qAtDraw := by
    apply Kernel.ext
    intro draw
    exact congrArg (fun k => k (parameter, draw.1)) qEstEq
  let qAtDrawProb : ∀ draw, Measure.IsProbability (qAtDraw draw) :=
    fun draw => (qUnbiased parameter).probability draw.1
  let jointDraw : Measure (Space.product (Space.product result.space nonnegativeBorel) nonnegativeBorel) :=
    (strictReciprocalWitness pRecip parameter).semiproduct qAtDraw (Kernel.IsSFinite.ofMarkov qAtDrawProb)
  have drawEq : (aideKLDrawFirstOrder (result := result) pRecipMeaning qEstMeaning).kernel (encoding.encode parameter) =
      jointDraw.map
        (fun triple => addExtLogValue
          (negateLogValue (encodeLog triple.1.2))
          (negateLogValue (encodeLog triple.2)))
        (MeasurableMap.comp addExtLogValue_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
              (MeasurableMap.comp (Space.second_measurable result.space nonnegativeBorel)
                (Space.first_measurable _ nonnegativeBorel)))
            (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
              (Space.second_measurable _ nonnegativeBorel)))) := by
    rw [aideKLDraw_delivers (result := result) pRecipMeaning qEstMeaning (encoding.encode parameter)]
    have pAt : pRecipMeaning.kernel (encoding.encode parameter) = strictReciprocalWitness pRecip parameter :=
      congrArg (fun k => k parameter) pRecipEq
    congr 1
    apply Measure.ext
    intro E hE
    have hLhs : ((pRecipMeaning.kernel (encoding.encode parameter)).semiproduct
          (qEstMeaning.kernel.precomp (fun draw : ty.denote base × NNReal => (draw.1, encoding.encode parameter))
            (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))))
          (Kernel.IsSFinite.ofMarkov fun draw =>
            qEstMeaning.kernel_isProbability (draw.1, encoding.encode parameter))) E =
        lintegral (pRecipMeaning.kernel (encoding.encode parameter)) (fun draw =>
          (qEstMeaning.kernel.precomp (fun d : ty.denote base × NNReal => (d.1, encoding.encode parameter))
            (Space.pair_measurable (Space.first_measurable result.space nonnegativeBorel)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter)))) draw
            (Set.preimage (fun qHat => (draw, qHat)) E)) :=
      Measure.semiproduct_apply _ _ _ hE
    rw [hLhs, Measure.semiproduct_apply _ _ _ hE, pAt]
    apply lintegral_congr
    intro draw
    rw [qAtDrawEq]
    rfl
  change ∃ mean : EReal,
    UpperExtendedIntegral
      ((aideKLDrawFirstOrder (result := result) pRecipMeaning qEstMeaning).kernel (encoding.encode parameter))
      extSumToCarrier mean ∧
    EReal.le (klEReal (pMeaning.kernel (encoding.encode parameter))
      (qMeaning.kernel (encoding.encode parameter))) mean
  rw [drawEq]
  have inlMeas : logWeightFirstOrder.space.Measurable (fun v => extSumToCarrier v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage
        (Sum.inr : base.Refined .all → (Ty.sum .unit (.real .all)).denote base)
        (fun v => extSumToCarrier v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ (realSpace .all).empty
  have preInl : Set.preimage
      (fun triple : (ty.denote base × NNReal) × NNReal =>
        addExtLogValue (negateLogValue (encodeLog triple.1.2)) (negateLogValue (encodeLog triple.2)))
      (fun v => extSumToCarrier v = .inl ()) =
      fun triple => triple.1.2 = NNReal.zero ∨ triple.2 = NNReal.zero := by
    refine Set.ext fun triple => ?_
    change extSumToCarrier (addExtLogValue
      (negateLogValue (encodeLog triple.1.2)) (negateLogValue (encodeLog triple.2))) = .inl () ↔ _
    rw [extSumToCarrier_addExtLogValue]
    have h1 : extSumToCarrier (negateLogValue (encodeLog triple.1.2)) = .inl () ↔
        triple.1.2 = NNReal.zero := by
      rw [← extSumToCarrier_encodeLog_eq_inl_iff triple.1.2]
      cases encodeLog triple.1.2 with
      | inl u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩
      | inr _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    have h2 : extSumToCarrier (negateLogValue (encodeLog triple.2)) = .inl () ↔
        triple.2 = NNReal.zero := by
      rw [← extSumToCarrier_encodeLog_eq_inl_iff triple.2]
      cases encodeLog triple.2 with
      | inl u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩
      | inr _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    cases hr : extSumToCarrier (negateLogValue (encodeLog triple.1.2)) with
    | inl u =>
        cases u
        exact ⟨fun _ => Or.inl (h1.mp hr), fun _ => rfl⟩
    | inr _ =>
        cases hq : extSumToCarrier (negateLogValue (encodeLog triple.2)) with
        | inl u =>
            cases u
            exact ⟨fun _ => Or.inr (h2.mp hq), fun _ => rfl⟩
        | inr _ =>
            refine ⟨fun h => (by cases h), fun hor => ?_⟩
            rcases hor with r0 | q0
            · have := h1.mpr r0; rw [hr] at this; cases this
            · have := h2.mpr q0; rw [hq] at this; cases this
  by_cases hInlPos : jointDraw (fun triple => triple.1.2 = NNReal.zero ∨ triple.2 = NNReal.zero) ≠ ENNReal.zero
  · refine ⟨EReal.top, Or.inl ⟨?_, rfl⟩, by cases klEReal _ _ <;> exact True.intro⟩
    rw [Measure.map_apply _ _ _ inlMeas, preInl]
    exact hInlPos
  · have hInlNull : jointDraw (fun triple => triple.1.2 = NNReal.zero ∨ triple.2 = NNReal.zero) = ENNReal.zero :=
      Classical.byContradiction hInlPos
    have bothPosAE : jointDraw.AE (fun triple => triple.1.2 ≠ NNReal.zero ∧ triple.2 ≠ NNReal.zero) :=
      Measure.NullSet.mono hInlNull fun triple hne =>
        Classical.byContradiction fun hNotOr =>
          hne ⟨fun r0 => hNotOr (Or.inl r0), fun q0 => hNotOr (Or.inr q0)⟩
    have fstEq : jointDraw.map Prod.fst (Space.first_measurable _ nonnegativeBorel) =
        strictReciprocalWitness pRecip parameter := by
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply _ _ _ hA,
        Measure.semiproduct_apply _ _ _ (Space.first_measurable _ nonnegativeBorel hA)]
      have sliceEq : (fun draw => qAtDraw draw (Set.preimage (fun w => (draw, w)) (Set.preimage Prod.fst A))) =
          ennrealIndicator A (fun _ => ENNReal.one) := by
        funext draw
        classical
        by_cases hd : A draw
        · rw [ennrealIndicator_of_mem hd]
          have preU : Set.preimage (fun w : NNReal => (draw, w)) (Set.preimage Prod.fst A) = Set.univ :=
            Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hd⟩
          rw [preU, (qAtDrawProb draw).univ_eq_one]
        · rw [ennrealIndicator_of_not_mem hd]
          have preE : Set.preimage (fun w : NNReal => (draw, w)) (Set.preimage Prod.fst A) = Set.empty :=
            Set.ext fun _ => ⟨fun h => hd h, False.elim⟩
          rw [preE, Measure.empty_apply]
      rw [sliceEq, lintegral_indicator _ A hA, lintegral_const, Measure.restrict_apply_univ,
        ENNReal.one_mul]
    have rPosAE : (strictReciprocalWitness pRecip parameter).AE (fun draw => draw.2 ≠ NNReal.zero) := by
      have rMeas : (Space.product result.space nonnegativeBorel).Measurable
          (fun draw : ty.denote base × NNReal => draw.2 ≠ NNReal.zero) :=
        Space.second_measurable result.space nonnegativeBorel
          (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
      have lifted := (Measure.ae_map_iff Prod.fst (Space.first_measurable _ nonnegativeBorel) rMeas).mpr
        (bothPosAE.mono fun triple h => h.1)
      rwa [fstEq] at lifted
    let pairMap : (ty.denote base × NNReal) × NNReal → ty.denote base × NNReal :=
      fun triple => (triple.1.1, triple.2)
    have pairMapMeas : MeasurableMap
        (Space.product (Space.product result.space nonnegativeBorel) nonnegativeBorel)
        (Space.product result.space nonnegativeBorel) pairMap :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable result.space nonnegativeBorel)
          (Space.first_measurable _ nonnegativeBorel))
        (Space.second_measurable _ nonnegativeBorel)
    have qHatPairMap : jointDraw.map pairMap pairMapMeas =
        (pMeaning.kernel (encoding.encode parameter)).semiproduct
          (qEst.witness.precomp (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
          (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability) := by
      apply Measure.ext
      intro E hE
      have sectMeas : ENNRealMeasurable result.space (fun z =>
          (qEst.witness.precomp (fun z' => (parameter, z')) (Kernel.pair_left_measurable parameter) z)
            (Set.preimage (fun v => (z, v)) E)) := by
        have hEq : (fun z =>
            (qEst.witness.precomp (fun z' => (parameter, z')) (Kernel.pair_left_measurable parameter) z)
              (Set.preimage (fun v => (z, v)) E)) =
            (fun z => Kernel.attach
              (qEst.witness.precomp (fun z' => (parameter, z')) (Kernel.pair_left_measurable parameter))
              (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability) z E) := by
          funext z
          rw [Kernel.attach_apply, Measure.map_apply _ _ (Kernel.pair_left_measurable z) hE]
        rw [hEq]
        exact (Kernel.attach _ _).measurable hE
      rw [Measure.map_apply _ _ _ hE,
        Measure.semiproduct_apply _ _ _ (pairMapMeas hE),
        Measure.semiproduct_apply _ _ _ hE, ← strictAt.marginal,
        lintegral_map _ _ (Space.first_measurable result.space nonnegativeBorel) sectMeas]
      rfl
    have estPosAE : ((pMeaning.kernel (encoding.encode parameter)).semiproduct
        (qEst.witness.precomp (fun z => (parameter, z)) (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) := by
      have wMeas : (Space.product result.space nonnegativeBorel).Measurable
          (fun pair : ty.denote base × NNReal => pair.2 ≠ NNReal.zero) :=
        Space.second_measurable result.space nonnegativeBorel
          (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
      have lifted := (Measure.ae_map_iff pairMap pairMapMeas wMeas).mpr
        (bothPosAE.mono fun triple h => h.2)
      rwa [qHatPairMap] at lifted
    have qNullZero : (pMeaning.kernel (encoding.encode parameter))
        (fun z => ENNReal.finite (qDen parameter z) = ENNReal.zero) = ENNReal.zero := by
      apply Classical.byContradiction
      intro hMissing
      have posInl := unbiasedEstimate_missing_support_pos_inl (qUnbiased parameter)
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability) hMissing
      have inlPairMeas : (Space.product result.space nonnegativeBorel).Measurable
          (fun pair : ty.denote base × NNReal => encodeLog pair.2 = .inl ()) := by
        have eq0 : (fun pair : ty.denote base × NNReal => encodeLog pair.2 = .inl ()) =
            Set.preimage Prod.snd (Set.complement (fun input : NNReal => input ≠ NNReal.zero)) :=
          Set.ext fun p => (encodeLog_eq_inl_iff p.2).trans
            ⟨fun h hn => hn h, Classical.not_not.mp⟩
        rw [eq0]
        exact Space.second_measurable result.space nonnegativeBorel
          (nonnegativeBorel.complement
            (weight_support_measurable (MeasurableMap.identity nonnegativeBorel)))
      rw [← qHatPairMap, Measure.map_apply _ _ _ inlPairMeas] at posInl
      have sub : Set.Subset (Set.preimage pairMap (fun pair => encodeLog pair.2 = .inl ()))
          (fun triple => triple.1.2 = NNReal.zero ∨ triple.2 = NNReal.zero) :=
        fun triple h => Or.inr ((encodeLog_eq_inl_iff triple.2).mp h)
      have leZero := Measure.mono jointDraw sub
      rw [hInlNull] at leZero
      exact posInl (ENNReal.eq_zero_of_le_zero leZero)
    have hAC : Measure.AbsolutelyContinuous (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) := by
      intro E hE hQZero
      rw [(hqDen parameter).eq_withDensity] at hQZero
      have refNull := (Measure.withDensity_apply_eq_zero_iff
        (finite_weight_measurable (qDenMeas parameter)) hE).mp hQZero
      have pZeroPart : (pMeaning.kernel (encoding.encode parameter))
          (Set.inter E (fun z => ENNReal.finite (qDen parameter z) = ENNReal.zero)) = ENNReal.zero :=
        Measure.NullSet.mono qNullZero fun _ h => h.2
      have pPosPart : (pMeaning.kernel (encoding.encode parameter))
          (Set.inter E (fun z => ENNReal.finite (qDen parameter z) ≠ ENNReal.zero)) = ENNReal.zero := by
        rw [(hpDen parameter).eq_withDensity]
        exact Measure.NullSet.withDensity refNull _
      have splitE : E = Set.union
          (Set.inter E (fun z => ENNReal.finite (qDen parameter z) = ENNReal.zero))
          (Set.inter E (fun z => ENNReal.finite (qDen parameter z) ≠ ENNReal.zero)) :=
        Set.ext fun z => by
          by_cases hz : ENNReal.finite (qDen parameter z) = ENNReal.zero
          · exact ⟨fun hE => Or.inl ⟨hE, hz⟩, fun h => h.elim And.left And.left⟩
          · exact ⟨fun hE => Or.inr ⟨hE, hz⟩, fun h => h.elim And.left And.left⟩
      rw [splitE]
      have leSum := Measure.union_le (pMeaning.kernel (encoding.encode parameter))
        (Set.inter E (fun z => ENNReal.finite (qDen parameter z) = ENNReal.zero))
        (Set.inter E (fun z => ENNReal.finite (qDen parameter z) ≠ ENNReal.zero))
      rw [pZeroPart, pPosPart, ENNReal.add_zero] at leSum
      exact ENNReal.eq_zero_of_le_zero leSum
    obtain ⟨entP, negLogQ, negLogR, negLogEst, entPInt, negLogQInt, rInt, estInt⟩ :=
      integrableWhenPos parameter hAC rPosAE estPosAE
    have qPosFinP : (pMeaning.kernel (encoding.encode parameter)).AE
        (fun z => ENNReal.finite (qDen parameter z) ≠ ENNReal.zero ∧
          ENNReal.finite (qDen parameter z) ≠ ENNReal.top) :=
      Measure.NullSet.mono qNullZero fun z hne =>
        Classical.byContradiction fun hne0 => hne ⟨hne0, ENNReal.finite_ne_top _⟩
    have rBound : Dedekind.le entP negLogR :=
      EReal.strictReciprocal_negLog_ge strictAt (pDenMeas parameter) (hpDen parameter)
        (refSigma parameter) rPosAE entPInt rInt
    have estBound : Dedekind.le negLogQ negLogEst :=
      unbiasedEstimate_semiproduct_jensen_neg_log_ge
        (pMeaning.kernel_isProbability (encoding.encode parameter))
        (finite_weight_measurable (qDenMeas parameter))
        (qUnbiased parameter) qPosFinP
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)
        estPosAE negLogQInt estInt
    have klDiffInt : HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
        (fun z => Dedekind.sub (logRatioReal (ENNReal.finite (pDen parameter z)))
          (logRatioReal (ENNReal.finite (qDen parameter z))))
        (Dedekind.add entP negLogQ) :=
      (entPInt.add negLogQInt).congr fun z => (Dedekind.sub_eq_add_neg _ _).symm
    have ⟨klEq, klNonneg⟩ := kl_eq_ofReal_common_base
      (pMeaning.kernel_isProbability (encoding.encode parameter))
      (qMeaning.kernel_isProbability (encoding.encode parameter))
      (finite_weight_measurable (pDenMeas parameter))
      (finite_weight_measurable (qDenMeas parameter))
      (hpDen parameter) (hqDen parameter) hAC klDiffInt
    have sumBound : Dedekind.le (Dedekind.add entP negLogQ) (Dedekind.add negLogR negLogEst) := by
      real_grind
    have jointRInt : HasRealIntegral jointDraw
        (fun triple => Dedekind.neg (logIntegral triple.1.2.toReal)) negLogR :=
      hasRealIntegral_comap_of_map_eq (Space.first_measurable _ nonnegativeBorel) fstEq rInt
    have jointEstInt : HasRealIntegral jointDraw
        (fun triple => Dedekind.neg (logIntegral triple.2.toReal)) negLogEst :=
      hasRealIntegral_comap_of_map_eq pairMapMeas qHatPairMap estInt
    have jointInt : HasRealIntegral jointDraw
        (fun triple => Dedekind.add (Dedekind.neg (logIntegral triple.1.2.toReal))
          (Dedekind.neg (logIntegral triple.2.toReal)))
        (Dedekind.add negLogR negLogEst) :=
      jointRInt.add jointEstInt
    refine ⟨EReal.ofReal (Dedekind.add negLogR negLogEst),
      Or.inr ⟨?_, Dedekind.add negLogR negLogEst, ?_, rfl⟩, ?_⟩
    · refine (Measure.ae_map_iff _ _ (logWeightFirstOrder.space.complement inlMeas)).mpr ?_
      exact bothPosAE.mono fun triple ⟨hr, hq⟩ hInl => by
        have mem : triple.1.2 = NNReal.zero ∨ triple.2 = NNReal.zero := by
          have hPre : Set.preimage
              (fun t : (ty.denote base × NNReal) × NNReal =>
                addExtLogValue (negateLogValue (encodeLog t.1.2)) (negateLogValue (encodeLog t.2)))
              (fun v => extSumToCarrier v = .inl ()) triple := hInl
          rwa [preInl] at hPre
        exact mem.elim hr hq
    · have payloadMeas : MeasurableMap logWeightFirstOrder.space borel
          (fun v => sumPayload (extSumToCarrier v)) := by
        have eqReal : (fun v => sumPayload (extSumToCarrier v)) = realOfLog := by
          funext v
          cases v with
          | inl u => cases u; rfl
          | inr r => rfl
        rw [eqReal]
        exact fun {set} h => realOfLog_measurable h
      refine HasRealIntegral.map _ payloadMeas ?_
      have compMeas : MeasurableMap
          (Space.product (Space.product result.space nonnegativeBorel) nonnegativeBorel) borel
          (fun triple => sumPayload (extSumToCarrier
            (addExtLogValue (negateLogValue (encodeLog triple.1.2))
              (negateLogValue (encodeLog triple.2))))) :=
        MeasurableMap.comp payloadMeas
          (MeasurableMap.comp addExtLogValue_measurable
            (Space.pair_measurable
              (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
                (MeasurableMap.comp (Space.second_measurable result.space nonnegativeBorel)
                  (Space.first_measurable _ nonnegativeBorel)))
              (MeasurableMap.comp (MeasurableMap.comp negateLogValue_measurable encodeLog_measurable)
                (Space.second_measurable _ nonnegativeBorel))))
      have aePayload : jointDraw.AEEq
          (fun triple => Dedekind.add (Dedekind.neg (logIntegral triple.1.2.toReal))
            (Dedekind.neg (logIntegral triple.2.toReal)))
          (fun triple => sumPayload (extSumToCarrier
            (addExtLogValue (negateLogValue (encodeLog triple.1.2))
              (negateLogValue (encodeLog triple.2))))) :=
        bothPosAE.mono fun triple ⟨hr, hq⟩ => by
          dsimp only
          rw [encodeLog_of_pos ((NNReal.zero_lt_iff_ne_zero _).mpr hr),
            encodeLog_of_pos ((NNReal.zero_lt_iff_ne_zero _).mpr hq)]
          rfl
      exact jointInt.congr_ae compMeas aePayload
    · unfold klEReal
      rw [klEq, ereal_ofENNReal_ofReal klNonneg]
      exact sumBound

/-- Certified AIDE `upperBoundExt` on `KL(P ‖ Q)` consuming log-domain answers
`ChurchLogStrictReciprocalAnswer` and `ChurchLogDensityEstimateAnswer`. -/
@[trust_claim] theorem aide_log_kl_upperBoundExt_of_answers
    {pProg qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pMeaning : FirstOrderInterpretation environment result pProg)
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (refSigma : ∀ parameter, Measure.SigmaFinite (reference parameter))
    (pLogRecip : ChurchLogStrictReciprocalAnswer source environment result pProg reference encoding)
    (qLogEst : ChurchLogDensityEstimateAnswer source environment result .prob qProg reference encoding)
    {pDen qDen : α → ty.denote base → NNReal}
    (pDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (pDen parameter))
    (qDenMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (qDen parameter))
    (hpDen : ∀ parameter,
      Measure.IsDensity (pMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (pDen parameter z)))
    (hqDen : ∀ parameter,
      Measure.IsDensity (qMeaning.kernel (encoding.encode parameter)) (reference parameter)
        (fun z => ENNReal.finite (qDen parameter z)))
    (qUnbiased : ∀ parameter,
      UnbiasedEstimate (fun z => ENNReal.finite (qDen parameter z))
        ((estimateOfLogDensityEstimate qLogEst).witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter)))
    (integrableWhenPos : ∀ parameter,
      Measure.AbsolutelyContinuous (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)) →
      (strictReciprocalWitness (strictReciprocalOfLog pLogRecip) parameter).AE (fun draw => draw.2 ≠ NNReal.zero) →
      ((pMeaning.kernel (encoding.encode parameter)).semiproduct
        ((estimateOfLogDensityEstimate qLogEst).witness.precomp (fun z => (parameter, z))
          (Kernel.pair_left_measurable parameter))
        (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability)).AE
        (fun pair => pair.2 ≠ NNReal.zero) →
      ∃ entP negLogQ negLogR negLogEst : Carrier,
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => logIntegral (pDen parameter z).toReal) entP ∧
        HasRealIntegral (pMeaning.kernel (encoding.encode parameter))
          (fun z => Dedekind.neg (logIntegral (qDen parameter z).toReal)) negLogQ ∧
        HasRealIntegral (strictReciprocalWitness (strictReciprocalOfLog pLogRecip) parameter)
          (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR ∧
        HasRealIntegral
          ((pMeaning.kernel (encoding.encode parameter)).semiproduct
            ((estimateOfLogDensityEstimate qLogEst).witness.precomp (fun z => (parameter, z))
              (Kernel.pair_left_measurable parameter))
            (Kernel.IsSFinite.ofMarkov (qUnbiased parameter).probability))
          (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideKLDraw (strictReciprocalOfLog pLogRecip).exhibit
          (estimateOfLogDensityEstimate qLogEst).exhibit),
      upperBoundExt
        (fun parameter => klEReal (pMeaning.kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ :=
  aide_kl_upperBoundExt_of_answers pMeaning qMeaning refSigma
    (strictReciprocalOfLog pLogRecip) (estimateOfLogDensityEstimate qLogEst)
    pDenMeas qDenMeas hpDen hqDen qUnbiased integrableWhenPos

/-- Certified AIDE `upperBoundExt` on Jeffreys divergence `J(P, Q)` realized by
`Code.aideJeffreysDraw`: independently runs forward `aideKLDraw pRecip qEst` and
reverse `aideKLDraw qRecip pEst` and adds them in `Unit ⊕ ℝ` (propagating
`inl ()` = `+∞` if either direction misses support). -/
@[trust_claim] theorem aide_jeffreys_upperBoundExt_of_answers
    {pProg qProg : context ⊢ Prob ty} {reference : Kernel source result.space}
    (pMeaning : FirstOrderInterpretation environment result pProg)
    (qMeaning : FirstOrderInterpretation environment result qProg)
    (pRecip : ChurchStrictReciprocalAnswer source environment result pProg reference encoding)
    (qRecip : ChurchStrictReciprocalAnswer source environment result qProg reference encoding)
    (qEst : ChurchDensityEstimateAnswer source environment result .prob qProg reference encoding)
    (pEst : ChurchDensityEstimateAnswer source environment result .prob pProg reference encoding)
    (fwdReading : FirstOrderInterpretation environment logWeightFirstOrder
      (Code.aideKLDraw pRecip.exhibit qEst.exhibit))
    (revReading : FirstOrderInterpretation environment logWeightFirstOrder
      (Code.aideKLDraw qRecip.exhibit pEst.exhibit))
    (fwdBound : upperBoundExt
      (fun parameter => klEReal (pMeaning.kernel (encoding.encode parameter))
        (qMeaning.kernel (encoding.encode parameter)))
      ⟨fwdReading.kernel.precomp encoding.encode encoding.measurable,
        fun _ v => extSumToCarrier v⟩)
    (revBound : upperBoundExt
      (fun parameter => klEReal (qMeaning.kernel (encoding.encode parameter))
        (pMeaning.kernel (encoding.encode parameter)))
      ⟨revReading.kernel.precomp encoding.encode encoding.measurable,
        fun _ v => extSumToCarrier v⟩) :
    ∃ reading : FirstOrderInterpretation environment logWeightFirstOrder
        (Code.aideJeffreysDraw pRecip.exhibit qRecip.exhibit qEst.exhibit pEst.exhibit),
      upperBoundExt
        (fun parameter => jeffreysEReal (pMeaning.kernel (encoding.encode parameter))
          (qMeaning.kernel (encoding.encode parameter)))
        ⟨reading.kernel.precomp encoding.encode encoding.measurable,
          fun _ v => extSumToCarrier v⟩ := by
  let renRev : FirstOrderInterpretation (FirstOrderContext.cons logWeightFirstOrder environment)
      logWeightFirstOrder
      ((Code.aideKLDraw qRecip.exhibit pEst.exhibit).rename (Renaming.weaken LogWeightTy)) :=
    revReading.rename (Renaming.weaken LogWeightTy)
      (FirstOrderContext.cons logWeightFirstOrder environment)
  let retSum : FirstOrderInterpretation
      (FirstOrderContext.cons logWeightFirstOrder
        (FirstOrderContext.cons logWeightFirstOrder environment))
      logWeightFirstOrder (.ret (Code.addExtLog (.var (.tail .head)) (.var .head))) :=
    FirstOrderInterpretation.ret (Code.addExtLog_pure rfl rfl)
  let reading : FirstOrderInterpretation environment logWeightFirstOrder
      (Code.aideJeffreysDraw pRecip.exhibit qRecip.exhibit qEst.exhibit pEst.exhibit) :=
    fwdReading.bind (renRev.bind retSum)
  refine ⟨reading, ?_⟩
  intro parameter
  let env := encoding.encode parameter
  let μ₁ := fwdReading.kernel env
  let μ₂ := revReading.kernel env
  have hμ₁ : Measure.IsProbability μ₁ := fwdReading.kernel_isProbability env
  have hμ₂ : Measure.IsProbability μ₂ := revReading.kernel_isProbability env
  let prodM := Measure.prod μ₁ μ₂ (Measure.SFinite.ofFinite hμ₂.to_finite)
  have drawEq : reading.kernel env =
      prodM.map (fun pair => addExtLogValue pair.1 pair.2) addExtLogValue_measurable := by
    refine (FirstOrderInterpretation.kernel_bind_apply logWeightFirstOrder reading
        (renRev.bind retSum) env).trans ?_
    apply Measure.ext
    intro E hE
    rw [Measure.bind_apply _ _ hE, Measure.map_apply _ _ _ hE,
      Measure.prod_apply μ₁ μ₂ (Measure.SFinite.ofFinite hμ₂.to_finite)
        (addExtLogValue_measurable hE)]
    apply lintegral_congr
    intro v₁
    rw [Kernel.precomp_apply]
    have innerEq : (renRev.bind retSum).kernel (v₁, env) =
        μ₂.map (fun v₂ => addExtLogValue v₁ v₂)
          (MeasurableMap.comp addExtLogValue_measurable
            (Space.pair_measurable (MeasurableMap.constant _ logWeightFirstOrder.space v₁)
              (MeasurableMap.identity logWeightFirstOrder.space))) := by
      refine (FirstOrderInterpretation.kernel_bind_apply logWeightFirstOrder (renRev.bind retSum)
          retSum (v₁, env)).trans ?_
      have renEq : renRev.kernel (v₁, env) = μ₂ :=
        (FirstOrderInterpretation.kernel_rename_apply renRev revReading (v₁, env)).trans
          (congrArg revReading.kernel (Renaming.eval_weaken base v₁ env))
      rw [renEq]
      refine (congrArg (Measure.bind μ₂) (Kernel.ext fun v₂ => ?_)).trans
        (Measure.bind_deterministic _ _ _)
      rw [Kernel.precomp_apply, Kernel.deterministic_apply]
      refine (FirstOrderInterpretation.kernel_ret_eval (Code.addExtLog_pure rfl rfl) retSum
          (v₂, v₁, env)).trans ?_
      rw [addExtLog_eval rfl rfl]
      simp only [phrase_eval, Var.get]
    rw [innerEq, Measure.map_apply _ _ _ hE]
    rfl
  change ∃ mean : EReal,
    UpperExtendedIntegral (reading.kernel env) extSumToCarrier mean ∧
    EReal.le (jeffreysEReal (pMeaning.kernel env) (qMeaning.kernel env)) mean
  rw [drawEq]
  have inlMeas : logWeightFirstOrder.space.Measurable (fun v => extSumToCarrier v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage
        (Sum.inr : base.Refined .all → (Ty.sum .unit (.real .all)).denote base)
        (fun v => extSumToCarrier v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ (realSpace .all).empty
  have preInl : Set.preimage (fun pair : LogWeightTy.denote base × LogWeightTy.denote base =>
        addExtLogValue pair.1 pair.2) (fun v => extSumToCarrier v = .inl ()) =
      fun pair => extSumToCarrier pair.1 = .inl () ∨ extSumToCarrier pair.2 = .inl () := by
    refine Set.ext fun pair => ?_
    change extSumToCarrier (addExtLogValue pair.1 pair.2) = .inl () ↔ _
    rw [extSumToCarrier_addExtLogValue]
    cases h1 : extSumToCarrier pair.1 with
    | inl u => cases u; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | inr _ =>
        cases h2 : extSumToCarrier pair.2 with
        | inl u => cases u; exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
        | inr _ =>
            refine ⟨fun h => (by cases h), fun hor => ?_⟩
            rcases hor with c1 | c2
            · cases c1
            · cases c2
  obtain ⟨e₁, int₁, le₁⟩ := fwdBound parameter
  obtain ⟨e₂, int₂, le₂⟩ := revBound parameter
  have fstM := prod_map_fst (μ := μ₁) (hν := hμ₂)
  have sndM := prod_map_snd (hμ := hμ₁) (hν := hμ₂)
  rcases int₁ with ⟨pos₁, rfl⟩ | ⟨ae₁, v₁, real₁, rfl⟩
  · refine ⟨EReal.top, Or.inl ⟨?_, rfl⟩, by cases jeffreysEReal _ _ <;> exact True.intro⟩
    rw [Measure.map_apply _ _ _ inlMeas, preInl]
    have sub : Set.Subset (Set.preimage Prod.fst (fun v => extSumToCarrier v = .inl ()))
        (fun pair => extSumToCarrier pair.1 = .inl () ∨ extSumToCarrier pair.2 = .inl ()) :=
      fun _ h => Or.inl h
    have leM := Measure.mono prodM sub
    rw [← Measure.map_apply prodM Prod.fst (Space.first_measurable _ _) inlMeas, fstM] at leM
    intro h0
    rw [h0] at leM
    exact pos₁ (ENNReal.eq_zero_of_le_zero leM)
  · rcases int₂ with ⟨pos₂, rfl⟩ | ⟨ae₂, v₂, real₂, rfl⟩
    · refine ⟨EReal.top, Or.inl ⟨?_, rfl⟩, by cases jeffreysEReal _ _ <;> exact True.intro⟩
      rw [Measure.map_apply _ _ _ inlMeas, preInl]
      have sub : Set.Subset (Set.preimage Prod.snd (fun v => extSumToCarrier v = .inl ()))
          (fun pair => extSumToCarrier pair.1 = .inl () ∨ extSumToCarrier pair.2 = .inl ()) :=
        fun _ h => Or.inr h
      have leM := Measure.mono prodM sub
      rw [← Measure.map_apply prodM Prod.snd (Space.second_measurable _ _) inlMeas, sndM] at leM
      intro h0
      rw [h0] at leM
      exact pos₂ (ENNReal.eq_zero_of_le_zero leM)
    · have aeProd1 : prodM.AE (fun pair => extSumToCarrier pair.1 ≠ .inl ()) :=
        (Measure.ae_map_iff Prod.fst (Space.first_measurable _ _)
          (logWeightFirstOrder.space.complement inlMeas)).mp (by rw [fstM]; exact ae₁)
      have aeProd2 : prodM.AE (fun pair => extSumToCarrier pair.2 ≠ .inl ()) :=
        (Measure.ae_map_iff Prod.snd (Space.second_measurable _ _)
          (logWeightFirstOrder.space.complement inlMeas)).mp (by rw [sndM]; exact ae₂)
      have bothAE := aeProd1.and aeProd2
      have intProd1 : HasRealIntegral prodM (fun pair => sumPayload (extSumToCarrier pair.1)) v₁ :=
        hasRealIntegral_comap_of_map_eq (Space.first_measurable _ _) fstM real₁
      have intProd2 : HasRealIntegral prodM (fun pair => sumPayload (extSumToCarrier pair.2)) v₂ :=
        hasRealIntegral_comap_of_map_eq (Space.second_measurable _ _) sndM real₂
      have payloadMeas : MeasurableMap logWeightFirstOrder.space borel
          (fun v => sumPayload (extSumToCarrier v)) := by
        have eqReal : (fun v => sumPayload (extSumToCarrier v)) = realOfLog := by
          funext v
          cases v with
          | inl u => cases u; rfl
          | inr r => rfl
        rw [eqReal]
        exact fun {set} h => realOfLog_measurable h
      refine ⟨EReal.ofReal (Dedekind.add v₁ v₂), Or.inr ⟨?_, Dedekind.add v₁ v₂, ?_, rfl⟩, ?_⟩
      · refine (Measure.ae_map_iff _ addExtLogValue_measurable
          (logWeightFirstOrder.space.complement inlMeas)).mpr ?_
        exact bothAE.mono fun pair ⟨h1, h2⟩ hInl => by
          have mem : extSumToCarrier pair.1 = .inl () ∨ extSumToCarrier pair.2 = .inl () := by
            have hPre : Set.preimage (fun p : LogWeightTy.denote base × LogWeightTy.denote base =>
                addExtLogValue p.1 p.2) (fun v => extSumToCarrier v = .inl ()) pair := hInl
            rwa [preInl] at hPre
          exact mem.elim h1 h2
      · refine HasRealIntegral.map addExtLogValue_measurable payloadMeas ?_
        have aeAdd : prodM.AEEq
            (fun pair => Dedekind.add (sumPayload (extSumToCarrier pair.1))
              (sumPayload (extSumToCarrier pair.2)))
            (fun pair => sumPayload (extSumToCarrier (addExtLogValue pair.1 pair.2))) :=
          bothAE.mono fun pair ⟨h1, h2⟩ => by
            dsimp only
            rw [extSumToCarrier_addExtLogValue]
            cases hc1 : extSumToCarrier pair.1 with
            | inl u => cases u; exact False.elim (h1 hc1)
            | inr a =>
                cases hc2 : extSumToCarrier pair.2 with
                | inl u => cases u; exact False.elim (h2 hc2)
                | inr b => rfl
        exact (intProd1.add intProd2).congr_ae
          (MeasurableMap.comp payloadMeas addExtLogValue_measurable) aeAdd
      · unfold jeffreysEReal Divergence.jeffreys
        rw [ereal_ofENNReal_add]
        exact erealAddUpper_le_addUpper le₁ le₂

/-- Certified `CUBO₂` / second-moment upper bound on `KL(normalize target ‖ proposal)`
and `log Z` directly from a `ChurchSecondMomentAnswer` on a randomized
importance sampler `proposal ⋉ est`. -/
@[trust_claim] theorem cubo2_of_secondMomentAnswer
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (targetMeaning : FirstOrderInterpretation environment result target)
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg)) sampler)
    (moment : ChurchSecondMomentAnswer source environment result encoding.encode
      encoding.measurable sampler)
    {density : α → ty.denote base → NNReal}
    (densityMeas : ∀ parameter, MeasurableMap result.space nonnegativeBorel (density parameter))
    (targetExact : ∀ parameter,
      targetMeaning.kernel (encoding.encode parameter) =
        (proposalMeaning.kernel (encoding.encode parameter)).withDensity
          (fun x => ENNReal.finite (density parameter x)))
    {Z : α → NNReal} (ZNeZero : ∀ parameter, Z parameter ≠ NNReal.zero)
    (massEq : ∀ parameter,
      targetMeaning.kernel (encoding.encode parameter) Set.univ = ENNReal.finite (Z parameter))
    (estKernel : α → Kernel result.space nonnegativeBorel)
    (unbiased : ∀ parameter, UnbiasedEstimate (fun x => ENNReal.finite (density parameter x))
      (estKernel parameter))
    (samplerSemiproduct : ∀ parameter,
      samplerMeaning.kernel (encoding.encode parameter) =
        (proposalMeaning.kernel (encoding.encode parameter)).semiproduct (estKernel parameter)
          (Kernel.IsSFinite.ofMarkov (unbiased parameter).probability))
    {s : α → NNReal} (sNeZero : ∀ parameter, s parameter ≠ NNReal.zero)
    (momentTotal : ∀ parameter, momentLaw moment parameter Set.univ = ENNReal.finite (s parameter)) :
    ∀ parameter,
      EReal.le
          (klEReal
            (Measure.normalize (targetMeaning.kernel (encoding.encode parameter))
              (Measure.IsNormalizable.of_finite_mass (massEq parameter) (ZNeZero parameter)))
            (proposalMeaning.kernel (encoding.encode parameter)))
          (EReal.ofReal (Dedekind.sub (logIntegral (s parameter).toReal)
            (Dedekind.add (logIntegral (Z parameter).toReal)
              (logIntegral (Z parameter).toReal)))) ∧
        Dedekind.le (logIntegral (Z parameter).toReal)
          (Dedekind.mul (Dedekind.inverse (Dedekind.add one one))
            (logIntegral (s parameter).toReal)) := by
  intro parameter
  have secEq : secondMoment
      ((proposalMeaning.kernel (encoding.encode parameter)).semiproduct (estKernel parameter)
        (Kernel.IsSFinite.ofMarkov (unbiased parameter).probability)) Set.univ =
      ENNReal.finite (s parameter) := by
    rw [← samplerSemiproduct parameter,
      ← moment_witness_reading_apply moment samplerMeaning parameter]
    exact momentTotal parameter
  exact cubo2_upperBound_logMass_and_kl
    (proposalMeaning.kernel_isProbability (encoding.encode parameter))
    (densityMeas parameter) (targetExact parameter) (ZNeZero parameter) (massEq parameter)
    (unbiased parameter) (sNeZero parameter) secEq

/-- Single-observation fiber inequality for Stochastic SDOS with exact
normalizer cancellation: for any observation `x` with positive finite normalizer
`Z` (`pTilde z = Z · pNorm z`), a strict reciprocal sampler `qRecip` of `Q` and
an unbiased density estimator `qEst` of `q` satisfy
`Jeffreys(posterior, Q) ≤ E[(log pTilde(z) - log pTilde(z')) + (-log qHat) + (-log rHat)]`,
cancelling `log Z` pointwise before integration. -/
@[trust_claim] theorem stochastic_sdos_fiber_bound {β : Type} {sp : Space β}
    {base posterior qLaw : Measure sp}
    {qRecip : Measure (Space.product sp nonnegativeBorel)}
    (baseSigma : Measure.SigmaFinite base)
    (postProb : Measure.IsProbability posterior)
    (qProb : Measure.IsProbability qLaw)
    {pNorm pTilde q : β → NNReal}
    (pNormMeas : MeasurableMap sp nonnegativeBorel pNorm)
    (qMeas : MeasurableMap sp nonnegativeBorel q)
    (hpNorm : Measure.IsDensity posterior base (fun z => ENNReal.finite (pNorm z)))
    (hq : Measure.IsDensity qLaw base (fun z => ENNReal.finite (q z)))
    (hAC1 : Measure.AbsolutelyContinuous posterior qLaw)
    (hAC2 : Measure.AbsolutelyContinuous qLaw posterior)
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero)
    (scaleEq : ∀ z, pTilde z = NNReal.mul Z (pNorm z))
    (strictQ : StrictReciprocal base qLaw qRecip)
    (rPosAE : qRecip.AE (fun draw => draw.2 ≠ NNReal.zero))
    {qEst : Kernel sp nonnegativeBorel}
    (unbiasedQ : UnbiasedEstimate (fun z => ENNReal.finite (q z)) qEst)
    (estPosAE : (posterior.semiproduct qEst
      (Kernel.IsSFinite.ofMarkov unbiasedQ.probability)).AE (fun pair => pair.2 ≠ NNReal.zero))
    {logPTildeP logPTildeQ negLogQP entQ negLogEst negLogR : Carrier}
    (logPTildePInt : HasRealIntegral posterior (fun z => logIntegral (pTilde z).toReal) logPTildeP)
    (logPTildeQInt : HasRealIntegral qLaw (fun z => logIntegral (pTilde z).toReal) logPTildeQ)
    (negLogQPInt : HasRealIntegral posterior (fun z => Dedekind.neg (logIntegral (q z).toReal))
      negLogQP)
    (entQInt : HasRealIntegral qLaw (fun z => logIntegral (q z).toReal) entQ)
    (estInt : HasRealIntegral (posterior.semiproduct qEst
        (Kernel.IsSFinite.ofMarkov unbiasedQ.probability))
      (fun pair => Dedekind.neg (logIntegral pair.2.toReal)) negLogEst)
    (rInt : HasRealIntegral qRecip (fun draw => Dedekind.neg (logIntegral draw.2.toReal)) negLogR) :
    ENNReal.le (Divergence.jeffreys posterior qLaw)
        (ENNReal.ofReal (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
          (Dedekind.add negLogEst negLogR))) ∧
      Dedekind.le zero (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ)
        (Dedekind.add negLogEst negLogR)) := by
  have zPos : Dedekind.lt zero Z.toReal := (NNReal.zero_lt_iff_ne_zero Z).mpr ZNeZero
  have pPosPost : posterior.AE (fun z => pNorm z ≠ NNReal.zero) := by
    have vanP : sp.Measurable (fun z => pNorm z = NNReal.zero) := by
      have h := (finite_weight_measurable pNormMeas).eq_set (ENNRealMeasurable.constant sp ENNReal.zero)
      have eqS : (fun z => pNorm z = NNReal.zero) = fun z => ENNReal.finite (pNorm z) = ENNReal.zero :=
        Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
      rw [eqS]
      exact h
    have pNull : posterior (fun z => pNorm z = NNReal.zero) = ENNReal.zero := by
      rw [hpNorm.eq_withDensity]
      apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable pNormMeas) vanP).mpr
      exact base.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
    exact Measure.NullSet.mono pNull fun _ h => Classical.byContradiction h
  have pPosQ : qLaw.AE (fun z => pNorm z ≠ NNReal.zero) := hAC2.ae pPosPost
  have qPosPost : posterior.AE (fun z => ENNReal.finite (q z) ≠ ENNReal.zero ∧
      ENNReal.finite (q z) ≠ ENNReal.top) := by
    have vanQ : sp.Measurable (fun z => ENNReal.finite (q z) = ENNReal.zero) :=
      (finite_weight_measurable qMeas).eq_set (ENNRealMeasurable.constant sp ENNReal.zero)
    have qNull : qLaw (fun z => ENNReal.finite (q z) = ENNReal.zero) = ENNReal.zero := by
      rw [hq.eq_withDensity]
      apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable qMeas) vanQ).mpr
      exact base.null_empty.mono fun _ m => m.2 m.1
    exact Measure.NullSet.mono (hAC1 vanQ qNull) fun _ h =>
      Classical.byContradiction fun hNot =>
        h ⟨fun hz => hNot hz, ENNReal.finite_ne_top _⟩
  have logShiftPost : posterior.AEEq
      (fun z => Dedekind.sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal))
      (fun z => logIntegral (pNorm z).toReal) :=
    pPosPost.mono fun z hz => by
      dsimp only
      rw [scaleEq z, NNReal.toReal_mul,
        log_mul Z.toReal (pNorm z).toReal zPos ((NNReal.zero_lt_iff_ne_zero _).mpr hz)]
      real_grind
  have logShiftQ : qLaw.AEEq
      (fun z => Dedekind.sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal))
      (fun z => logIntegral (pNorm z).toReal) :=
    pPosQ.mono fun z hz => by
      dsimp only
      rw [scaleEq z, NNReal.toReal_mul,
        log_mul Z.toReal (pNorm z).toReal zPos ((NNReal.zero_lt_iff_ne_zero _).mpr hz)]
      real_grind
  have logPNormMeas : MeasurableMap sp borel (fun z => logIntegral (pNorm z).toReal) :=
    MeasurableMap.comp log_measurable (MeasurableMap.comp weight_toReal_measurable pNormMeas)
  have logPNormPInt : HasRealIntegral posterior (fun z => logIntegral (pNorm z).toReal)
      (Dedekind.sub logPTildeP (logIntegral Z.toReal)) :=
    (logPTildePInt.sub (HasRealIntegral.const postProb (logIntegral Z.toReal))).congr_ae
      logPNormMeas logShiftPost
  have logPNormQInt : HasRealIntegral qLaw (fun z => logIntegral (pNorm z).toReal)
      (Dedekind.sub logPTildeQ (logIntegral Z.toReal)) :=
    (logPTildeQInt.sub (HasRealIntegral.const qProb (logIntegral Z.toReal))).congr_ae
      logPNormMeas logShiftQ
  have fwdDiffInt : HasRealIntegral posterior
      (fun z => Dedekind.sub (logRatioReal (ENNReal.finite (pNorm z)))
        (logRatioReal (ENNReal.finite (q z))))
      (Dedekind.add (Dedekind.sub logPTildeP (logIntegral Z.toReal)) negLogQP) :=
    (logPNormPInt.add negLogQPInt).congr fun z => (Dedekind.sub_eq_add_neg _ _).symm
  have revDiffInt : HasRealIntegral qLaw
      (fun z => Dedekind.sub (logRatioReal (ENNReal.finite (q z)))
        (logRatioReal (ENNReal.finite (pNorm z))))
      (Dedekind.sub entQ (Dedekind.sub logPTildeQ (logIntegral Z.toReal))) :=
    entQInt.sub logPNormQInt
  have ⟨kl1Eq, kl1Nonneg⟩ := kl_eq_ofReal_common_base postProb qProb
    (finite_weight_measurable pNormMeas) (finite_weight_measurable qMeas) hpNorm hq hAC1 fwdDiffInt
  have ⟨kl2Eq, kl2Nonneg⟩ := kl_eq_ofReal_common_base qProb postProb
    (finite_weight_measurable qMeas) (finite_weight_measurable pNormMeas) hq hpNorm hAC2 revDiffInt
  have rBound : Dedekind.le entQ negLogR :=
    EReal.strictReciprocal_negLog_ge strictQ qMeas hq baseSigma rPosAE entQInt rInt
  have estBound : Dedekind.le negLogQP negLogEst :=
    unbiasedEstimate_semiproduct_jensen_neg_log_ge postProb (finite_weight_measurable qMeas)
      unbiasedQ qPosPost (Kernel.IsSFinite.ofMarkov unbiasedQ.probability) estPosAE negLogQPInt estInt
  have exactSum : Dedekind.add
        (Dedekind.add (Dedekind.sub logPTildeP (logIntegral Z.toReal)) negLogQP)
        (Dedekind.sub entQ (Dedekind.sub logPTildeQ (logIntegral Z.toReal))) =
      Dedekind.add (Dedekind.sub logPTildeP logPTildeQ) (Dedekind.add negLogQP entQ) := by
    real_grind
  have leTotal : Dedekind.le
      (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ) (Dedekind.add negLogQP entQ))
      (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ) (Dedekind.add negLogEst negLogR)) := by
    real_grind
  have totalNonneg : Dedekind.le zero
      (Dedekind.add (Dedekind.sub logPTildeP logPTildeQ) (Dedekind.add negLogEst negLogR)) :=
    Dedekind.le_trans (exactSum ▸ Dedekind.add_nonnegative kl1Nonneg kl2Nonneg) leTotal
  refine ⟨?_, totalNonneg⟩
  unfold Divergence.jeffreys
  rw [kl1Eq, kl2Eq, ← ENNReal.ofReal_add kl1Nonneg kl2Nonneg, exactSum]
  exact ENNReal.ofReal_monotone leTotal

/-- Integrated Stochastic SDOS `upperBoundEReal` on `jointJeffreysAgainst`:
integrating `stochastic_sdos_fiber_bound` over `x ~ marginal` yields a certified
upper bound on `ExpectedJeffreys` with `log Z(x)` cancelled pointwise on every
shared observation `x`. -/
@[trust_claim] theorem stochastic_sdos_upperBound {γ β τ : Type}
    {obsSp : Space γ} {latSp : Space β} {tables : Space τ}
    {joint : Measure (Space.product latSp obsSp)}
    {marginal : Measure obsSp} (hMarg : Measure.IsProbability marginal)
    {posterior proposal : Kernel obsSp latSp}
    (hPost : ∀ x, Measure.IsProbability (posterior x))
    (hProp : ∀ x, Measure.IsProbability (proposal x))
    (disint : joint.map Prod.swap (Space.swap_measurable latSp obsSp) =
      marginal.semiproduct posterior (Kernel.IsSFinite.ofMarkov hPost))
    (dPQ : Kernel.RadonNikodymDerivative posterior proposal)
    (dQP : Kernel.RadonNikodymDerivative proposal posterior)
    {fiberBound : γ → Carrier}
    (fiberMeas : MeasurableMap obsSp borel fiberBound)
    (fiberGe : marginal.AE (fun x =>
      ENNReal.le (Divergence.jeffreys (posterior x) (proposal x)) (ENNReal.ofReal (fiberBound x)) ∧
        Dedekind.le zero (fiberBound x)))
    {est : RealBoundEstimator (Space.discrete Unit) tables}
    {totalVal : Carrier}
    (margInt : HasRealIntegral marginal fiberBound totalVal)
    (estInt : HasRealIntegral (est.draws ()) (est.estimate ()) totalVal) :
    upperBoundEReal
      (fun _ : Unit => EReal.ofENNReal
        (jointJeffreysAgainst joint proposal (Kernel.IsSFinite.ofMarkov hProp)))
      est := by
  intro u
  cases u
  refine ⟨totalVal, estInt, ?_⟩
  rw [jointJeffreysAgainst_eq_expectedJeffreys hMarg hPost hProp disint dPQ dQP]
  unfold Divergence.expectedJeffreys
  have nonnegAE : marginal.AE (fun x => Dedekind.le zero (fiberBound x)) :=
    fiberGe.mono fun _ h => h.2
  have totalNonneg : Dedekind.le zero totalVal := by
    let clamped : γ → Carrier := fun x => (NNReal.ofReal (fiberBound x)).toReal
    have clampedMeas : MeasurableMap obsSp borel clamped :=
      MeasurableMap.comp toReal_measurable (ofReal_measurable.comp fiberMeas).measurableMap
    have clampedAE : marginal.AEEq fiberBound clamped :=
      nonnegAE.mono fun x hx => (NNReal.toReal_ofReal hx).symm
    exact HasRealIntegral.value_nonnegative (fun _ => (NNReal.ofReal _).property)
      (margInt.congr_ae clampedMeas clampedAE)
  have lIntEq : lintegral marginal (fun x => ENNReal.ofReal (fiberBound x)) =
      ENNReal.ofReal totalVal := by
    obtain ⟨_, posM, negM, hPos, hNeg, hVal⟩ := hasRealIntegral_iff_parts.mp margInt
    have negZeroAE : marginal.AE (fun x => ENNReal.ofReal (Dedekind.neg (fiberBound x)) = ENNReal.zero) :=
      nonnegAE.mono fun x hx => ENNReal.ofReal_eq_zero_iff.mpr (neg_nonpositive_iff.mp hx)
    rw [lintegral_eq_zero_of_ae_zero negZeroAE] at hNeg
    have negM0 : negM = NNReal.zero := ENNReal.finite_injective hNeg.symm
    rw [negM0, NNReal.toReal_zero, Dedekind.sub_zero] at hVal
    rw [hPos, hVal]
    exact (ENNReal.ofReal_toReal_finite posM).symm
  have expLe : ENNReal.le (lintegral marginal (fun x => Divergence.jeffreys (posterior x) (proposal x)))
      (ENNReal.ofReal totalVal) := by
    rw [← lIntEq]
    exact lintegral_mono_ae (fiberGe.mono fun _ h => h.1)
  rw [← ereal_ofENNReal_ofReal totalNonneg]
  exact (ereal_ofENNReal_le_iff _ _).mpr expLe

/-- Disintegrated Stochastic SDOS `upperBoundEReal` on `jointJeffreysAgainst`:
connects a `ConditionsAnswer` (from `Density.Condition`) disintegrating `joint`
into `obsRef` and `slice := cond.exhibit` with a fiberwise Stochastic SDOS
upper bound (such as `stochastic_sdos_fiber_bound` or
`metaPair_stochastic_sdos_fiber_bound` on an SIR/CSMC/RAVI proposal `prop`)
without requiring `fallback` points or tractable `log q(z | x)`. -/
@[trust_claim] theorem stochasticSdosViaDisintegration
    {α τ : Type} {source : Space α} {tables : Space τ}
    {context : Ctx} {Z X : Ty}
    {environment : FirstOrderContext context}
    (zType : FirstOrder Z) (xType : FirstOrder X)
    {encode : α → Env base context}
    (encMeas : MeasurableMap source environment.space encode)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {joint : Code context .prob (.product Z X)}
    (cond : Core.Law.LawAnswer
      (Density.Condition.conditionsAt (Exact.Encoded.lawEncoding encMeas) Z X
        (Density.Kernel.lawReference xType obsRef obsRefFinite))
      joint)
    (jointM : FirstOrderInterpretation environment (.product zType xType) joint)
    (sliceM : FirstOrderInterpretation (FirstOrderContext.cons xType environment) zType cond.exhibit)
    (prop : α → Kernel xType.space zType.space)
    (propProb : ∀ a x, Measure.IsProbability (prop a x))
    (dPQ : ∀ a, Kernel.RadonNikodymDerivative
      (Density.Bounds.normalizedSliceOrProp
        (sliceM.kernel.precomp (fun pair : α × X.denote base => (pair.2, encode pair.1))
          (Density.Bounds.extendedEncode_measurable xType encMeas))
        a (prop a))
      (prop a))
    (dQP : ∀ a, Kernel.RadonNikodymDerivative
      (prop a)
      (Density.Bounds.normalizedSliceOrProp
        (sliceM.kernel.precomp (fun pair : α × X.denote base => (pair.2, encode pair.1))
          (Density.Bounds.extendedEncode_measurable xType encMeas))
        a (prop a)))
    {fiberBound : α → X.denote base → Carrier}
    (fiberMeas : ∀ a, MeasurableMap xType.space borel (fiberBound a))
    (fiberGe : ∀ a, (Measure.secondMarginal (jointM.kernel (encode a))).AE (fun x =>
      ENNReal.le
        (Divergence.jeffreys
          (Density.Bounds.normalizedSliceOrProp
            (sliceM.kernel.precomp (fun pair : α × X.denote base => (pair.2, encode pair.1))
              (Density.Bounds.extendedEncode_measurable xType encMeas))
            a (prop a) x)
          (prop a x))
        (ENNReal.ofReal (fiberBound a x)) ∧
      Dedekind.le zero (fiberBound a x)))
    {est : RealBoundEstimator source tables}
    {totalVal : α → Carrier}
    (margInt : ∀ a, HasRealIntegral (Measure.secondMarginal (jointM.kernel (encode a)))
      (fiberBound a) (totalVal a))
    (estInt : ∀ a, HasRealIntegral (est.draws a) (est.estimate a) (totalVal a)) :
    upperBoundEReal
      (fun a => EReal.ofENNReal
        (jointJeffreysAgainst (jointM.kernel (encode a)) (prop a)
          (Kernel.IsSFinite.ofMarkov (propProb a))))
      est := by
  have ck := Density.Condition.ConditionsAnswer.toConditionsKernel
    zType xType encMeas obsRefFinite cond jointM sliceM
  intro a
  have margProb : Measure.IsProbability (Measure.secondMarginal (jointM.kernel (encode a))) := by
    refine ⟨?_⟩
    rw [Measure.secondMarginal_apply _ xType.space.univ, Set.preimage_univ,
      (jointM.kernel_isProbability (encode a)).univ_eq_one]
  let postK := Density.Bounds.normalizedSliceOrProp
    (sliceM.kernel.precomp (fun pair : α × X.denote base => (pair.2, encode pair.1))
      (Density.Bounds.extendedEncode_measurable xType encMeas))
    a (prop a)
  have postProb : ∀ x, Measure.IsProbability (postK x) :=
    Density.Bounds.normalizedSliceOrProp_isProbability _ a (prop a) (propProb a)
  have disint : (jointM.kernel (encode a)).map Prod.swap (Space.swap_measurable zType.space xType.space) =
      (Measure.secondMarginal (jointM.kernel (encode a))).semiproduct postK
        (Kernel.IsSFinite.ofMarkov postProb) :=
    Density.Bounds.normalizedSliceOrProp_disintegration ck a
      (jointM.kernel_isProbability (encode a)).to_finite (prop a) (propProb a)
  let unitEst : RealBoundEstimator (Space.discrete Unit) tables :=
    { draws := Kernel.const (Space.discrete Unit) (est.draws a)
      estimate := fun _ t => est.estimate a t }
  exact stochastic_sdos_upperBound margProb postProb (propProb a) disint (dPQ a) (dQP a)
    (fiberMeas a) (fiberGe a) (est := unitEst) (margInt a) (estInt a) ()

end CertifiedWeightedBounds

end RePPL.Inference.Weighted.Bounds
