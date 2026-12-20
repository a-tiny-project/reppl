module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Attempt
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Mass
public import RePPL.Inference.Exact.Weighting
public import RePPL.Ch.Meaning.Retry.WithinKernel
public import RePPL.Ch.Meaning.Safe.Normalize
public import RePPL.Ch.Meaning.Retry.BoundedAttempt
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Retry.Law
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Carrier.Uniform
public import Probability.Measure.Integral.Density.Basic
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Integral.Real
public import Probability.Measure.Normalization
public import Probability.Measure.Normalization.Integral
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Tools: derived theorems that turn one request into another.

A plan in RePPL/Inference/Exact/Plan.lean leaves a hole when the source does not
already denote what was asked. A tool fills such a hole by producing a
different program together with the certificate relating the two laws. Every
tool here delivers Church code, reads each program at its safety, and states
its certificate as an equation between exact measures.

`rejection` is the first. Its site is a normalized source,
`promote (normalizeOk scored)`, which no generative program denotes directly.
Its public answer is the promoted retry of one attempt, whose law is the
model's wherever the attempt accepts with positive mass; the state-loop law
supplies that. Its internal answer is the promoted bounded retry, a program
that returns either explicit exhaustion or a sample. The attempt's conditional
law is the normalized accepted measure of one attempt, which is independent of
the budget. Exhaustion has exactly the geometric mass of repeated rejection.

What the tool does not supply is that one attempt accepts with the requested
law. That is the rejection argument itself, and it is a premise of the tool,
named and open rather than admitted. A bound on a real weight discharges it:
`ChurchBound` synthesizes the attempt and proves its evidence.

`importance` is the second. A proposal and the scored model's density against
it give a probability draw with a weight. Positive finite scored mass makes
this a form of the normalized model's sampling request: proper weighting up to
a constant. The properly weighted certificate is a change of measure.

`quotientRule` is the third. Its site is an expectation under a normalized
source, where the law is given as a quotient and neither half of that quotient
is what the request asked for. The tool splits the request into two
unnormalized ones, the numerator and the mass, and joins their delivered values
by dividing behind the positive classifier, which the value language has. Its
premise is that the mass is positive and finite: the same fact `normalizeOk`
needs to promote, written as a number rather than as an existence claim.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Tools

open RePPL.Inference.Exact.Requests

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α}

section Rejection

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}

/-- The rejection mass of an attempt at its supplied safe reading. -/
@[trust_claim] noncomputable abbrev attemptRejection (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (input : Env base context) : ENNReal :=
  Kernel.rejection reading.kernel input

/-- The full accepted submeasure of an attempt at its supplied safe reading. -/
@[trust_claim] noncomputable abbrev attemptAcceptance (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt) :
    Kernel environment.space result.space :=
  Kernel.accepted reading.kernel

/-- A probability attempt's accepted submeasure is normalizable at positive
acceptance. This statement supplies no global promotion witness. -/
@[trust_claim] theorem attempt_normalizable (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (input : Env base context)
    (positive : ENNReal.lt ENNReal.zero (attemptAcceptance result reading input Set.univ)) :
    Measure.IsNormalizable (attemptAcceptance result reading input) :=
  Kernel.retry_exit_normalizable (Kernel.rejection reading.kernel)
    (Kernel.rejection_measurable reading.kernel) (Kernel.accepted reading.kernel)
    (FirstOrderInterpretation.retry_conservative (e := environment) (o := result) reading) input
    positive

/-- Readings of the same safe attempt have the same accepted kernel. -/
@[trust_claim] theorem attemptAcceptance_eq (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (left right : FirstOrderInterpretation environment (.sum .unit result) attempt) :
    attemptAcceptance result left = attemptAcceptance result right :=
  rfl

/-- Readings of the same safe attempt have the same rejection mass. -/
@[trust_claim] theorem attemptRejection_eq (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (left right : FirstOrderInterpretation environment (.sum .unit result) attempt) :
    attemptRejection result left = attemptRejection result right :=
  rfl

/-- The certificate concerns one attempt: its accepted law, positive accepted
mass and the geometric ceiling at the selected positive budget. -/
@[trust_claim] structure RejectionEvidence (result : FirstOrder ty)
    (target : Kernel environment.space result.space) {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (count : Nat) (bound : Env base context → ENNReal) (encode : α → Env base context) : Type where
  accepts : ∀ parameter, ENNReal.lt ENNReal.zero
    (attemptAcceptance result reading (encode parameter) Set.univ)
  conditional : ∀ parameter,
    Measure.normalize (attemptAcceptance result reading (encode parameter))
      (attempt_normalizable result reading (encode parameter) (accepts parameter)) =
      target (encode parameter)
  exhaustion : ∀ parameter, ENNReal.le
    (ENNReal.pow (attemptRejection result reading (encode parameter)) (count + 1))
    (bound (encode parameter))

/-- One-attempt evidence transports between equal targets and readings. -/
@[trust_claim] def RejectionEvidence.transport {result : FirstOrder ty}
    {target other : Kernel environment.space result.space} {attempt : context ⊢ Prob (Option ty)}
    {reading replacement : FirstOrderInterpretation environment (.sum .unit result) attempt}
    {count : Nat} {bound : Env base context → ENNReal} {encode : α → Env base context}
    (evidence : RejectionEvidence result target reading count bound encode)
    (same : target = other) : RejectionEvidence result other replacement count bound encode := by
  cases same
  exact evidence

/-- A ceiling on one-attempt rejection gives the positive-budget geometric
ceiling without assuming anything about the outgoing program. -/
@[trust_claim] def RejectionEvidence.ofRejectionCeiling {result : FirstOrder ty}
    {target : Kernel environment.space result.space} {attempt : context ⊢ Prob (Option ty)}
    {reading : FirstOrderInterpretation environment (.sum .unit result) attempt} (count : Nat)
    (ceiling : Env base context → ENNReal) {encode : α → Env base context}
    (accepts : ∀ parameter,
      ENNReal.lt ENNReal.zero (attemptAcceptance result reading (encode parameter) Set.univ))
    (conditional : ∀ parameter,
      Measure.normalize (attemptAcceptance result reading (encode parameter))
          (attempt_normalizable result reading (encode parameter) (accepts parameter)) =
        target (encode parameter))
    (rejects : ∀ parameter,
      ENNReal.le (attemptRejection result reading (encode parameter))
        (ceiling (encode parameter))) :
    RejectionEvidence result target reading count
      (fun input => ENNReal.pow (ceiling input) (count + 1)) encode where
  accepts := accepts
  conditional := conditional
  exhaustion parameter := ENNReal.pow_le_pow (rejects parameter) (count + 1)

/-- Safe fuel and a safe attempt produce a probability-valued bounded retry,
including zero fuel and attempts that always reject. -/
@[trust_claim] theorem retryWithinReading (result : FirstOrder ty) {fuel : context ⊢ ℕ}
    {attempt : context ⊢ Prob (Option ty)} (fuelSafe : Meaning.Safe fuel Set.univ)
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt) :
    FirstOrderInterpretation environment (.sum .unit result)
      (.promote (Surface.Derived.RetryWithin.retryWithin fuel attempt)) :=
  ⟨Meaning.Safe.promote_retryWithin fuel attempt fuelSafe reading.safe⟩

/-- The actual runtime fuel equals `count + 1` at each encoded input. At that
positive budget, the retry has the certified one-attempt conditional law and
geometric exhaustion bound. -/
@[trust_claim] theorem rejection_law (result : FirstOrder ty)
    {target : Kernel environment.space result.space} {fuel : context ⊢ ℕ}
    {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (fuelSafe : Meaning.Safe fuel Set.univ)
    (delivered : FirstOrderInterpretation environment (.sum .unit result)
      (.promote (Surface.Derived.RetryWithin.retryWithin fuel attempt)))
    (count : Nat) {bound : Env base context → ENNReal} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (fuelAt : ∀ parameter,
      Meaning.Safe.Meaning.meaning fuel fuelSafe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment (encode parameter)) =
        count + 1)
    (evidence : RejectionEvidence result target reading count bound encode) :
    Attempt.SamplingAttemptLaw (target.precomp encode measurable)
      (delivered.kernel.precomp encode measurable) (fun parameter => bound (encode parameter)) := by
  let body : FirstOrderInterpretation environment (.sum .unit result)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt) :=
    FirstOrderInterpretation.retryWithin (e := environment) (o := result) fuelSafe reading
  have kernels (parameter : α) : delivered.kernel (encode parameter) =
      body.kernel (encode parameter) :=
    FirstOrderInterpretation.kernel_promote_apply (e := environment) (o := .sum .unit result)
      delivered body (encode parameter)
  have accepted (parameter : α) : Attempt.attemptAccepted
        (delivered.kernel.precomp encode measurable) parameter =
      Kernel.accepted body.kernel (encode parameter) := by
    change (delivered.kernel (encode parameter)).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) result.space) =
      (body.kernel (encode parameter)).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) result.space)
    exact congrArg
      (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
        measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) result.space))
      (kernels parameter)
  have bodySuccess (parameter : α) : Measure.IsNormalizable
      (Kernel.accepted body.kernel (encode parameter)) :=
    FirstOrderInterpretation.retryWithin_success_normalizable (e := environment) (o := result) body
      reading fuelSafe (encode parameter) (fuelAt parameter) (evidence.accepts parameter)
  have success (parameter : α) : Measure.IsNormalizable
      (Attempt.attemptAccepted (delivered.kernel.precomp encode measurable) parameter) :=
    Eq.mpr
      (congrArg (fun measure : Measure result.space => Measure.IsNormalizable measure)
        (accepted parameter))
      (bodySuccess parameter)
  refine { probability := fun parameter => delivered.kernel_isProbability (encode parameter)
           success := success,
           law := ?_,
           failure := ?_ }
  · intro parameter
    exact (Measure.normalize_congr (accepted parameter) (success parameter)
        (bodySuccess parameter)).trans
      ((FirstOrderInterpretation.retryWithin_normalize_success (e := environment) (o := result) body
          reading fuelSafe (encode parameter) (fuelAt parameter) (evidence.accepts parameter)).trans
        (evidence.conditional parameter))
  · intro parameter
    change ENNReal.le
      (delivered.kernel (encode parameter) (Sum.elim Set.univ (fun _ => False))) _
    rw [kernels parameter,
      FirstOrderInterpretation.retryWithin_exhausted (e := environment) (o := result) body reading
        fuelSafe (encode parameter),
      fuelAt parameter]
    exact evidence.exhaustion parameter

/-- A full-kernel loop certificate retains positive acceptance at every raw
input. Its conditional field still concerns one attempt, not the retry. -/
@[trust_claim] structure LoopEvidence (result : FirstOrder ty)
    (target : Kernel environment.space result.space) {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt) :
    Type where
  ready : ∀ input, ENNReal.lt ENNReal.zero (attemptAcceptance result reading input Set.univ)
  conditional : ∀ input
    (accepts : ENNReal.lt ENNReal.zero (attemptAcceptance result reading input Set.univ)),
    Measure.normalize (attemptAcceptance result reading input)
      (attempt_normalizable result reading input accepts) = target input

/-- The all-input readiness certificate makes the s-finite retry promote
globally. No encoded-only mass certificate is used to construct its safety. -/
@[trust_claim] theorem loopReading (result : FirstOrder ty)
    {target : Kernel environment.space result.space} {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (evidence : LoopEvidence result target reading) :
    FirstOrderInterpretation environment result
      (.promote (Surface.Derived.Retry.retry attempt)) := by
  apply FirstOrderInterpretation.promote (e := environment) (o := result)
    (FirstOrderInterpretation.retry (e := environment) (o := result) reading)
  intro input
  rw [FirstOrderInterpretation.kernel_retry_normalize (e := environment) (o := result)
      (FirstOrderInterpretation.retry (e := environment) (o := result) reading) reading input
      (evidence.ready input)]
  exact Measure.normalize_isProbability _ _

/-- At the held promoted reading, retry has the target kernel certified by
the one-attempt conditional law. -/
@[trust_claim] theorem loop_law (result : FirstOrder ty)
    {target : Kernel environment.space result.space} {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (delivered : FirstOrderInterpretation environment result
      (.promote (Surface.Derived.Retry.retry attempt)))
    (evidence : LoopEvidence result target reading) : delivered.kernel = target := by
  apply Kernel.ext
  intro input
  exact (FirstOrderInterpretation.kernel_promote_retry_normalize (e := environment) (o := result)
      delivered reading input (evidence.ready input)).trans
    (evidence.conditional input (evidence.ready input))

/-- Full-kernel loop evidence transports without changing its readiness domain. -/
@[trust_claim] def LoopEvidence.transport {result : FirstOrder ty}
    {target other : Kernel environment.space result.space} {attempt : context ⊢ Prob (Option ty)}
    {reading replacement : FirstOrderInterpretation environment (.sum .unit result) attempt}
    (evidence : LoopEvidence result target reading) (same : target = other) :
    LoopEvidence result other replacement := by
  cases same
  exact evidence

end Rejection

/-! ### Importance

A proposal a caller can draw from and a density of the scored law against it
give a properly weighted draw. The draw keeps the proposal's law; its weight
reconstructs the scored measure, whose mass scales the normalized target.
-/

/-- The program a weighted sampler delivers: draw from the proposal, and pair
the draw with the density read at that draw. -/
@[trust_claim] def weightedProgram {context : Ctx} {ty : Ty} (proposal : context ⊢ Prob ty)
    (density : (context, ty) ⊢ ℝ≥0) : context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let draw ← proposal
    pure (draw, density)

/-- Reading a delivered density at a fixed parameter environment. -/
@[trust_claim] theorem density_value_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) :
    MeasurableMap result.space nonnegativeBorel (fun point => density.eval (point, input)) :=
  MeasurableMap.comp (density.evidence.measurable)
    (Space.pair_measurable (MeasurableMap.identity result.space)
      (MeasurableMap.constant result.space environment.space input))

/-- Pairing each draw with the density read at it. -/
@[trust_claim] theorem weighted_pair_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) :
    MeasurableMap result.space (Space.product result.space nonnegativeBorel)
      (fun point => (point, density.eval (point, input))) :=
  Space.pair_measurable (MeasurableMap.identity result.space)
    (density_value_measurable environment result density input)

/-- Deliver a kernel of value-weight pairs as λCh probability code.
Each output pairs a value of type `ty` with a finite nonnegative real weight.
`environment` and `result` supply the first-order measurable interpretations,
and `encode`, with proof `measurable`, maps request parameters to environments.
An exhibit realizes a requested kernel when it has a safe interpretation
whose kernel, read at every encoded parameter, agrees with the requested
kernel. This interface certifies the meaning of the delivered pairs. A
weighted-sampling request separately requires them to be properly weighted
for a target. -/
@[implicit_reducible, trust_claim] def churchWeightedFamily (source : Space α) {context : Ctx}
    {ty : Ty} (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (Kernel source (Space.product result.space nonnegativeBorel)) where
  Exhibit := context ⊢ Prob (ty × ℝ≥0)
  realizes program kernel :=
    ∃ reading : FirstOrderInterpretation environment
      (.product result (.real .nonneg)) program,
      (reading.kernel).precomp encode measurable = kernel

/-- The delivered pair is pure when the density is. -/
@[trust_claim] theorem weightedPair_pure {context : Ctx} {ty : Ty} (total : ty.total = true)
    {density : (context, ty) ⊢ ℝ≥0} (densityPure : Pure density) :
    Pure (.pair (.var .head) density : (context, ty) ⊢ ty × ℝ≥0) := by
  change Phrase.admitted _ = true
  simp_all [Phrase.admitted]

/-- The delivered program is safe everywhere when its proposal and its
density are. -/
@[trust_claim] theorem weightedProgramFirstOrder {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (weightedProgram proposal density.value) :=
  proposalMeaning.bind ⟨Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) densitySafe)⟩

/-- The delivered program read from its proposal's safety has the proposal's
kernel pushed onto pairs by the density. -/
@[trust_claim] theorem weightedProgram_delivers {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) (input : Env base context) :
    (weightedProgramFirstOrder proposalMeaning density densitySafe).kernel input =
      (proposalMeaning.kernel input).map (fun point => (point, density.eval (point, input)))
        (weighted_pair_measurable environment result density input) :=
  (FirstOrderInterpretation.kernel_bind_ret result
      (weightedPair_pure result.total density.evidence.pure) (weightedProgramFirstOrder
          proposalMeaning density densitySafe)
      ⟨Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) densitySafe)⟩ input (by
        simp only [phrase_eval, Var.get]
        exact weighted_pair_measurable environment result density input)).trans
    (by simp only [phrase_eval, Var.get] <;> rfl)

/-- A weighted sampler for a continuous model, delivered as Church code. The
program draws a pair: a value and the weight carried with it. -/
abbrev ChurchWeightedUpToConstantAnswer (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (Plan.sampleRequest (Church.churchFamily source environment result .prob encode measurable))
        (churchWeightedFamily source environment result encode measurable)
        Weighting.weightedUpToConstant).pullback
      (Plan.familyView source environment result encode measurable))
    (.promote (Code.normalizeOk scored))

/-! #### Importance from the supplied safe proposal and density -/

/-- The existing weighted-program provider and the actual density derivative
give proper weighting of the scored target at every encoded parameter. -/
@[trust_claim] theorem importance_law_kernel (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {proposal : context ⊢ Prob ty} {target : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (derivative : Kernel.RadonNikodymDerivative target
      (proposalMeaning.kernel.precomp encode measurable))
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ)
    (reads : ∀ parameter point,
      ENNReal.finite (density.eval (point, encode parameter)) =
        derivative.density parameter point) :
    Plan.WeightedSampleLaw target
      (((weightedProgramFirstOrder proposalMeaning density densitySafe).kernel).precomp encode
        measurable) := by
  intro parameter
  have reconstruct := derivative.reconstruct parameter
  rw [Kernel.precomp_apply] at reconstruct
  rw [Kernel.precomp_apply,
    RePPL.Inference.Exact.Tools.weightedProgram_delivers (environment := environment) (result := result)
      proposalMeaning density densitySafe (encode parameter)]
  refine importance_weighted (proposalMeaning.kernel_isProbability (encode parameter))
    (density_value_measurable environment result density (encode parameter)) ?_
  rw [show (fun point => ENNReal.finite (density.eval (point, encode parameter))) =
      derivative.density parameter
      from funext (reads parameter)]
  exact reconstruct

/-- A held normalized model and encoded positive finite scored mass turn
importance's proper weighting into the normalized law with that same mass as
scale. Global model safety is supplied independently of the encoded mass. -/
@[trust_claim] theorem importance_normalized_law (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (model : FirstOrderInterpretation environment result (.promote (Code.normalizeOk scored)))
    (scoredReading : FirstOrderInterpretation environment result scored)
    (mass : Weighting.MassEvidence (scoredReading.kernel.precomp encode measurable))
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (derivative : Kernel.RadonNikodymDerivative (scoredReading.kernel.precomp encode measurable)
      (proposalMeaning.kernel.precomp encode measurable))
    (density : Plan.ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ)
    (reads : ∀ parameter point,
      ENNReal.finite (density.eval (point, encode parameter)) =
        derivative.density parameter point) :
    Weighting.WeightedUpToConstant (model.kernel.precomp encode measurable)
      (((weightedProgramFirstOrder proposalMeaning density densitySafe).kernel).precomp encode
        measurable) :=
  Weighting.weightedUpToConstant_of_properlyWeighted
    (scoredReading.kernel.precomp encode measurable) (model.kernel.precomp encode measurable)
    (((weightedProgramFirstOrder proposalMeaning density densitySafe).kernel).precomp encode
      measurable)
    (importance_law_kernel source environment result encode measurable proposalMeaning derivative
      density densitySafe reads)
    mass fun parameter => by
      refine (Kernel.precomp_apply _ _ _ _).trans ?_
      refine (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply model scoredReading
          (encode parameter) (mass.normalizable parameter)).trans
        ?_
      exact Measure.normalize_congr (Kernel.precomp_apply _ _ _ _).symm _ _

/-! #### Rejection synthesized from a genuinely safe bound -/

/-- A bound retains its analytical contract at every raw environment. Safety
of the weight and bound is supplied independently of purity and measurability. -/
@[trust_claim] structure ChurchBound {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (weight : (context, ty) ⊢ ℝ) : Type where
  weight_pure : Pure weight
  weight_measurable :
    ValueMeasurable (FirstOrderContext.cons result environment) (.real .all) weight weight_pure
  weight_safe : Meaning.Safe weight Set.univ
  bound : context ⊢ ℝ
  bound_pure : Pure bound
  bound_measurable : ValueMeasurable environment (.real .all) bound bound_pure
  bound_safe : Meaning.Safe bound Set.univ
  positive : ∀ input, lt zero (bound.eval base bound_pure input).val
  dominates : ∀ input sampled,
    le (weight.eval base weight_pure (sampled, input)).val (bound.eval base bound_pure input).val

namespace ChurchBound

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}

/-- The score consumes actual weight safety, and the return reads the sampled
value below the score's Unit binder. -/
@[trust_claim] theorem conditionStep (bound : ChurchBound environment result weight) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) result
      (.bind (.score (.clamp weight)) (.ret (.var (.tail .head)))) := by
  let scored : FirstOrderInterpretation (FirstOrderContext.cons result environment) .unit
      (.score (.clamp weight)) := ⟨Meaning.Safe.score (Meaning.Safe.unary _ bound.weight_safe)⟩
  let returned : FirstOrderInterpretation
      (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)) result
      (.ret (.var (.tail .head))) :=
    FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)) (o := result)
      result.total
  exact scored.bind returned

/-- The actual scaled-comparison attempt draws the proposal before Uniform. -/
@[trust_claim] theorem attempt (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) :
    FirstOrderInterpretation environment (.sum .unit result)
      (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound.bound) :=
  FirstOrderInterpretation.boundedAttempt (e := environment) (o := result) a bound.weight_safe
    bound.bound_safe

/-- Conditioning binds the proposal to its derived safe score-return reading. -/
@[trust_claim] theorem conditioned (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) :
    FirstOrderInterpretation environment result (Code.condition proposal (.clamp weight)) :=
  a.bind bound.conditionStep

/-- The reciprocal bound is a finite, nonzero scalar at every raw input. -/
@[trust_claim] noncomputable def scale (bound : ChurchBound environment result weight)
    (input : Env base context) : ENNReal :=
  ENNReal.ofReal (inverse (bound.bound.eval base bound.bound_pure input).val)

@[trust_claim] theorem scale_finite (bound : ChurchBound environment result weight)
    (input : Env base context) : ENNReal.Finite (bound.scale input) :=
  ENNReal.ofReal_finite _

@[trust_claim] theorem scale_nonzero (bound : ChurchBound environment result weight)
    (input : Env base context) : bound.scale input ≠ ENNReal.zero :=
  fun vanished =>
    (inverse_of_positive_positive (bound.positive input)).right
      (ENNReal.ofReal_eq_zero_iff.mp vanished)

/-- The lower owner identifies the full accepted measure, including signed
weights clamped by ofReal. This is stronger than a total-mass identity. -/
@[trust_claim] theorem accepted_density (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    attemptAcceptance result (bound.attempt a) input =
      (a.kernel input).withDensity (fun sampled =>
        ENNReal.ofReal (div (weight.eval base bound.weight_pure (sampled, input)).val
          (bound.bound.eval base bound.bound_pure input).val)) :=
  FirstOrderInterpretation.kernel_boundedAttempt_accepted (e := environment) (o := result)
    (bound.attempt a) a bound.weight_pure bound.bound_pure bound.weight_safe bound.bound_safe input
    (bound.positive input) (bound.dominates input)

/-- The full accepted measure factors through the actual conditioned reading. -/
@[trust_claim] theorem accepted_measure (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    attemptAcceptance result (bound.attempt a) input =
      Measure.smul (bound.scale input) ((bound.conditioned a).kernel input) :=
  FirstOrderInterpretation.kernel_boundedAttempt_accepted_condition (e := environment) (o := result)
    (bound.attempt a) a (bound.conditioned a) bound.conditionStep bound.weight_pure bound.bound_pure
    bound.weight_safe bound.bound_safe input (bound.positive input) (bound.dominates input)

/-- Accepted mass is the conditioned evidence divided by the positive bound. -/
@[trust_claim] theorem acceptance_mass (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    attemptAcceptance result (bound.attempt a) input Set.univ =
      ENNReal.mul (bound.scale input) ((bound.conditioned a).kernel input Set.univ) :=
  (congrArg (fun measure : Measure result.space => measure Set.univ)
      (bound.accepted_measure a input)).trans
    (Measure.smul_apply_measurable _ _ (Space.univ _))

/-- The geometric rejection ceiling keeps the original evidence-over-bound
expression, including zero conditioned mass. -/
@[trust_claim] noncomputable def rejection (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    ENNReal :=
  ENNReal.sub ENNReal.one
    (ENNReal.mul (bound.scale input) ((bound.conditioned a).kernel input Set.univ))

@[trust_claim] theorem rejection_eq (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    attemptRejection result (bound.attempt a) input = bound.rejection a input :=
  FirstOrderInterpretation.kernel_boundedAttempt_rejection (e := environment) (o := result)
    (bound.attempt a) a (bound.conditioned a) bound.conditionStep bound.weight_pure bound.bound_pure
    bound.weight_safe bound.bound_safe input (bound.positive input) (bound.dominates input)

/-- Positive acceptance is equivalent to finite nonzero conditioned mass.
Neither positivity nor finiteness of that mass is assumed from domination. -/
@[trust_claim] theorem accepts_iff (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal) (input : Env base context) :
    ENNReal.lt ENNReal.zero (attemptAcceptance result (bound.attempt a) input Set.univ) ↔
      Measure.IsNormalizable ((bound.conditioned a).kernel input) := by
  constructor
  · intro accepts
    have finite := (attempt_normalizable result (bound.attempt a) input accepts).finite.univ_finite
    rw [bound.acceptance_mass a input] at accepts finite
    refine ⟨⟨ENNReal.finite_iff_ne_top.mpr fun top => ?_⟩, fun zeroMass => ?_⟩
    · rw [top, ENNReal.mul_top_of_ne_zero (bound.scale_nonzero input)] at finite
      exact ENNReal.finite_iff_ne_top.mp finite rfl
    · rw [zeroMass, ENNReal.mul_zero] at accepts
      exact ENNReal.zero_lt_iff_ne_zero.mp accepts rfl
  · intro defined
    rw [bound.acceptance_mass a input]
    apply ENNReal.zero_lt_iff_ne_zero.mpr
    intro vanished
    rcases ENNReal.mul_eq_zero_iff.mp vanished with scaleZero | massZero
    · exact bound.scale_nonzero input scaleZero
    · exact defined.nonzero massZero

/-- Normalize the full factorization using explicit certificates on both
measures, then consume the held normalized model's kernel law. -/
@[trust_claim] theorem conditionalLaw (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal)
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))))
    (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero
      (attemptAcceptance result (bound.attempt a) input Set.univ)) :
    Measure.normalize (attemptAcceptance result (bound.attempt a) input)
        (attempt_normalizable result (bound.attempt a) input accepts) = model.kernel input := by
  have defined := (bound.accepts_iff a input).mp accepts
  have scaledDefined := defined.smul (bound.scale_finite input) (bound.scale_nonzero input)
  exact (Measure.normalize_congr (bound.accepted_measure a input)
      (attempt_normalizable result (bound.attempt a) input accepts) scaledDefined).trans
    ((Measure.normalize_smul ((bound.conditioned a).kernel input) defined (bound.scale input)
        scaledDefined).trans
      (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply (e := environment) (o := result)
        model (bound.conditioned a) input defined).symm)

/-- An unbounded loop needs finite nonzero evidence at every raw input. -/
@[trust_claim] noncomputable def evidence (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal)
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))))
    (defined : ∀ input, Measure.IsNormalizable ((bound.conditioned a).kernel input)) :
    LoopEvidence result model.kernel (bound.attempt a) where
  ready input := (bound.accepts_iff a input).mpr (defined input)
  conditional input accepts := bound.conditionalLaw a model input accepts

/-- The synthesized loop has the held normalized model's full kernel. -/
@[trust_claim] theorem loop_law (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal)
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))))
    (defined : ∀ input, Measure.IsNormalizable ((bound.conditioned a).kernel input))
    (delivered : FirstOrderInterpretation environment result
      (.promote (Surface.Derived.Retry.retry
        (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound.bound)))) :
    delivered.kernel = model.kernel :=
  RePPL.Inference.Exact.Tools.loop_law result (bound.attempt a) delivered
    (bound.evidence a model defined)

/-- Encoded normalizability suffices for the bounded law. It supplies no
all-raw promotion certificate. The exhaustion bound remains (1-Z/M)^(count+1). -/
@[trust_claim] noncomputable def rejectionEvidence (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal)
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))))
    (encode : α → Env base context)
    (defined : ∀ parameter,
      Measure.IsNormalizable ((bound.conditioned a).kernel (encode parameter)))
    (count : Nat) :
    RejectionEvidence result model.kernel (bound.attempt a) count
      (fun input => ENNReal.pow (bound.rejection a input) (count + 1)) encode :=
  RejectionEvidence.ofRejectionCeiling (environment := environment) (result := result)
    (target := model.kernel) (reading := bound.attempt a) count (bound.rejection a)
    (encode := encode)
    (fun parameter => (bound.accepts_iff a (encode parameter)).mpr (defined parameter))
    (fun parameter =>
      bound.conditionalLaw a model (encode parameter)
        ((bound.accepts_iff a (encode parameter)).mpr (defined parameter)))
    (fun parameter => by
      rw [bound.rejection_eq a (encode parameter)]
      exact ENNReal.le_refl _)

/-- At the actual safe runtime fuel count+1, the synthesized retry satisfies
all four fields of the SamplingAttemptLaw, including its geometric bound. -/
@[trust_claim] theorem bounded_law (bound : ChurchBound environment result weight)
    (a : FirstOrderInterpretation environment result proposal)
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))))
    {fuel : context ⊢ ℕ} (fuelSafe : Meaning.Safe fuel Set.univ)
    (delivered : FirstOrderInterpretation environment (.sum .unit result)
      (.promote (Surface.Derived.RetryWithin.retryWithin fuel
        (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound.bound))))
    (count : Nat) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (fuelAt : ∀ parameter,
      Meaning.Safe.Meaning.meaning fuel fuelSafe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment (encode parameter)) =
        count + 1)
    (defined : ∀ parameter,
      Measure.IsNormalizable ((bound.conditioned a).kernel (encode parameter))) :
    Attempt.SamplingAttemptLaw (model.kernel.precomp encode measurable)
      (delivered.kernel.precomp encode measurable)
      (fun parameter => ENNReal.pow (bound.rejection a (encode parameter)) (count + 1)) :=
  RePPL.Inference.Exact.Tools.rejection_law result (bound.attempt a) fuelSafe delivered count encode
    measurable fuelAt (bound.rejectionEvidence a model encode defined count)

end ChurchBound

/-! ### Plans

Each plan asks for the safety of the programs it reads, then for the evidence
its tool consumes, and returns an answer whose exhibit is Church code. A budget
of `count + 1` attempts is the natural literal `count + 1`, which is safe and
reads as itself at every input.
-/

section Plans

variable {context : Ctx} {ty : Ty}

/-- The literal budget of `count + 1` attempts. -/
abbrev budget (count : Nat) : context ⊢ ℕ :=
  let amount := count + 1
  ch% amount

theorem budget_safe (count : Nat) : Meaning.Safe (budget (context := context) count) Set.univ :=
  Meaning.Safe.nat _

theorem budget_at (environment : FirstOrderContext context) (count : Nat)
    (input : Env base context) :
    Meaning.Safe.Meaning.meaning (budget (context := context) count) (budget_safe count)
        (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input) = count + 1 :=
  Meaning.Safe.Rules.nat_apply _ _ _

/-- A budgeted attempt for a continuous model, delivered as Church code. The
answer's source is the model, and its exhibit is the promoted bounded retry. -/
abbrev ChurchAttemptAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (program : context ⊢ Prob ty)
    (bound : α → ENNReal) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (Plan.sampleRequest (Church.churchFamily source environment result .prob encode measurable))
        (Church.churchFamily source environment (.sum .unit result) .prob encode measurable)
        (Attempt.attemptBounded bound)).pullback
      (Plan.familyView source environment result encode measurable))
    program

/-- `rejection`, as a plan. Its premises are the model's safety, one
attempt's safety, and the rejection argument for that attempt. What it returns
is the promoted bounded retry with the budgeted contract proved: the
conditional law of the model, positive acceptance at every parameter, and
exhaustion within the requested bound.

The budget is `count + 1`, because conditioning on success is defined only when
at least one attempt runs. -/
@[trust_claim] def rejectionPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (program : context ⊢ Prob ty)
    (attempt : context ⊢ Prob (Option ty)) (count : Nat) (bound : Env base context → ENNReal) :
    Refinement (ChurchAttemptAnswer source environment result encode measurable program
      (fun parameter => bound (encode parameter))) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun model =>
    Refinement.dependent (Meaning.Safe attempt Set.univ) fun attemptSafe =>
      let reading : FirstOrderInterpretation environment (.sum .unit result) attempt :=
        ⟨attemptSafe⟩
      Refinement.dependent
        (RejectionEvidence result
          (⟨model⟩ : FirstOrderInterpretation environment result program).kernel reading count bound
          encode)
        fun evidence =>
          let delivered := retryWithinReading result (budget_safe count) reading
          Refinement.solved (Core.Answer.ofView
            (Plan.familyView source environment result encode measurable)
            (Plan.familyView_safe source environment result encode measurable program model)
            (Attempt.samplingAttemptAnswer rfl
              (rejection_law result reading (budget_safe count) delivered count encode measurable
                (fun parameter => budget_at environment count (encode parameter)) evidence)
              ⟨(ch% promote (Surface.Derived.RetryWithin.retryWithin (budget count) attempt) : Code
                  context .prob (.sum .unit ty)),
                ⟨delivered, rfl⟩⟩))

/-- The delivery a normalized hole takes: the promoted retry with its law. The
readings and the evidence only prove the law, so they never reach compiled
code. -/
@[macro_inline, trust_claim] def loopDelivery {environment : FirstOrderContext context}
    (result : FirstOrder ty) {target : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    (reading : FirstOrderInterpretation environment (.sum .unit result) attempt)
    (evidence : LoopEvidence result target reading) :
    Plan.Deliverable environment result .prob target :=
  ⟨ch% promote (Surface.Derived.Retry.retry attempt), loopReading result reading evidence,
    loop_law result reading _ evidence⟩

/-- `rejection` at a sampling request. The answer is the ordinary sampling
answer: its exhibit is the promoted retry, and nothing in it names a budget. -/
@[trust_claim] def loopPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (program : context ⊢ Prob ty)
    (attempt : context ⊢ Prob (Option ty)) :
    Refinement (Plan.ChurchSampleAnswer source environment result encode measurable program) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun model =>
    Refinement.dependent (Meaning.Safe attempt Set.univ) fun attemptSafe =>
      let reading : FirstOrderInterpretation environment (.sum .unit result) attempt :=
        ⟨attemptSafe⟩
      Refinement.dependent
        (LoopEvidence result (⟨model⟩ : FirstOrderInterpretation environment result program).kernel
          reading)
        fun evidence =>
          Refinement.solved (Plan.churchSampleAnswer source environment result encode measurable
            ⟨model⟩ ((loopDelivery result reading evidence).restrict encode measurable))

/-- `rejection` from a bound, at a normalized delivery. The delivery is the
promoted retry of the synthesized attempt. The premises are the bound, which a
`@[church]` bound supplies, the proposal's safety, and finite nonzero
conditioned mass at every input. -/
@[trust_claim] def boundedPlan {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}
    (model : FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight))))) :
    Refinement (Plan.Deliverable environment result .prob model.kernel) :=
  Refinement.dependent (ChurchBound environment result weight) fun bound =>
    Refinement.dependent (Meaning.Safe proposal Set.univ) fun proposalSafe =>
      let reading : FirstOrderInterpretation environment result proposal := ⟨proposalSafe⟩
      Refinement.dependent
        (∀ input, Measure.IsNormalizable ((bound.conditioned reading).kernel input)) fun defined =>
          Refinement.solved
            (loopDelivery result (bound.attempt reading) (bound.evidence reading model defined))

/-- The counted retry of the synthesized attempt, as the internal attempt
answer. Its exhaustion bound is geometric in the rejection mass the bound
determines, `(1 - Z / M) ^ (count + 1)` for evidence `Z` and bound `M`. -/
@[trust_claim] def boundedRejectionPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {proposal : context ⊢ Prob ty}
    {weight : (context, ty) ⊢ ℝ} (bound : ChurchBound environment result weight)
    (proposalReading : FirstOrderInterpretation environment result proposal) (count : Nat) :
    Refinement (ChurchAttemptAnswer source environment result encode measurable
      (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))) (fun parameter =>
        ENNReal.pow (bound.rejection proposalReading (encode parameter)) (count + 1))) :=
  Refinement.dependent
    (Meaning.Safe (.promote (Code.normalizeOk (Code.condition proposal (.clamp weight)))) Set.univ)
    fun model =>
      Refinement.dependent
        (∀ parameter,
          Measure.IsNormalizable ((bound.conditioned proposalReading).kernel (encode parameter)))
        fun defined =>
          let delivered :=
            retryWithinReading result (budget_safe count) (bound.attempt proposalReading)
          Refinement.solved (Core.Answer.ofView
            (Plan.familyView source environment result encode measurable)
            (Plan.familyView_safe source environment result encode measurable _ model)
            (Attempt.samplingAttemptAnswer rfl
              (bound.bounded_law proposalReading ⟨model⟩ (budget_safe count) delivered count encode
                measurable (fun parameter => budget_at environment count (encode parameter))
                defined)
              ⟨(ch% promote (Surface.Derived.RetryWithin.retryWithin (budget count)
                  (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound.bound)) :
                  Code context .prob (.sum .unit ty)), ⟨delivered, rfl⟩⟩))

/-- The importance plan for a normalized scored source. Its premises name the
safety of the normalized and scored sources, positive finite mass at the
encoded parameters, a safe proposal, and the pointwise density of the scored
law against that proposal. The density is a pure value, so it is safe. -/
@[trust_claim, qualified_plan proposal] def importancePlan (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (proposal : context ⊢ Prob ty) :
    Refinement
      (ChurchWeightedUpToConstantAnswer source environment result encode measurable scored) :=
  Refinement.dependent (Meaning.Safe (.promote (Code.normalizeOk scored)) Set.univ) fun model =>
    let modelReading : FirstOrderInterpretation environment result
        (.promote (Code.normalizeOk scored)) := ⟨model⟩
    Refinement.dependent (Meaning.Safe scored Set.univ) fun scoredSafe =>
      let scoredReading : FirstOrderInterpretation environment result scored := ⟨scoredSafe⟩
      Refinement.dependent (Weighting.MassEvidence (scoredReading.kernel.precomp encode measurable))
        fun mass =>
          Refinement.dependent (Meaning.Safe proposal Set.univ) fun proposalSafe =>
            let proposalReading : FirstOrderInterpretation environment result proposal :=
              ⟨proposalSafe⟩
            Refinement.dependent
              (Kernel.RadonNikodymDerivative (scoredReading.kernel.precomp encode measurable)
                (proposalReading.kernel.precomp encode measurable))
              fun derivative =>
                Refinement.dependent
                  (Core.Request.Realizer (Plan.churchDensityFamily environment result encode)
                    derivative.density)
                  fun implementation =>
                    let densitySafe : Meaning.Safe implementation.exhibit.value Set.univ :=
                      Meaning.Safe.of_pure implementation.exhibit.evidence.pure _
                    let weighted :=
                      weightedProgramFirstOrder proposalReading implementation.exhibit densitySafe
                    Refinement.solved (Core.Answer.ofView
                      (Plan.familyView source environment result encode measurable)
                      (Plan.familyView_safe source environment result encode measurable _ model)
                      (Core.Answer.ofGuarantee
                        (anchor := Plan.sampleRequest
                          (Church.churchFamily source environment result .prob encode measurable))
                        (interface := churchWeightedFamily source environment result encode
                          measurable)
                        (g := Weighting.weightedUpToConstant) rfl
                        (exact := modelReading.kernel.precomp encode measurable)
                        (candidate := (weighted.kernel).precomp encode measurable)
                        ⟨rfl, fun parameter => modelReading.kernel_isProbability (encode parameter)⟩
                        (importance_normalized_law source environment result encode measurable
                          modelReading scoredReading mass proposalReading derivative
                          implementation.exhibit densitySafe implementation.realization)
                        ⟨weightedProgram proposal implementation.exhibit.value, weighted, rfl⟩))

/-! ### The quotient rule

An expectation under a normalized source is a quotient of two unnormalized
expectations. Both halves are requests the caller can already make of the
unnormalized source, and the value language divides by a positive real behind
its classifier, so the answer is Church code and not a Lean function.
-/

/-- The numerator over a delivered mass, behind the positive classifier. A
mass the classifier refuses reads zero; the quotient rule reads the value only
at positive mass. -/
@[implicit_reducible, trust_claim] def _root_.RePPL.Inference.Exact.Plan.ChurchValue.quotient
    {environment : FirstOrderContext context}
    (numerator denominator : Plan.ChurchValue environment (.real .all)) :
    Plan.ChurchValue environment (.real .all) where
  value :=
    let top := (numerator.weaken (.real .positive)).value
    ch% match toPositive? denominator.value with
      | inl absent => 0
      | inr positive => top / positive
  evidence :=
    ⟨_,
      ValueMeasurable.sumCases .unit (.real .positive)
        (ValueMeasurable.unary (.classify .positive) denominator.evidence.measurable)
        (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
        (ValueMeasurable.binary (.div rfl) (numerator.weaken (.real .positive)).evidence.measurable
          (ValueMeasurable.var _ .head))⟩

/-- At a positive mass the quotient value is the numerator over the mass. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.quotient_eval
    {environment : FirstOrderContext context}
    (numerator denominator : Plan.ChurchValue environment (.real .all)) (input : Env base context)
    (positive : lt zero (denominator.eval input).val) :
    ((numerator.quotient denominator).eval input).val =
      div (numerator.eval input).val (denominator.eval input).val := by
  have classified : UnaryOp.eval base (.classify .positive)
        (denominator.value.eval base denominator.evidence.pure input) =
      .inr ⟨(denominator.eval input).val, positive⟩ :=
    Carrier.Uniform.toPositive_of_positive positive
  unfold Plan.ChurchValue.eval Plan.ChurchValue.quotient
  simp only [phrase_eval]
  rw [classified]
  exact congrArg (fun value => div value.val (denominator.eval input).val)
    (numerator.weaken_value_eval (.real .positive) _ _ input)

/-- `quotientRule`: an expectation under a normalized source is the
unnormalized expectation over the unnormalized mass. The third and fourth
premises are the numerator request on the unnormalized source and its delivery;
the second and fifth are the denominator and its delivery. -/
@[trust_claim] def quotientPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (unnormalized : context ⊢ Measure ty) (integrand : α → ty.denote base → Carrier) :
    Refinement (Plan.ChurchRealIntegralAnswer source environment result encode measurable .prob
      (.promote (Code.normalizeOk unnormalized)) integrand) :=
  Refinement.dependent (Meaning.Safe unnormalized Set.univ) fun sourceSafe =>
    let sourceReading : FirstOrderInterpretation environment result unnormalized := ⟨sourceSafe⟩
    Refinement.dependent (Mass.UnnormalizedMass sourceReading.kernel) fun weights =>
      let modelReading := sourceReading.promoteNormalizeOk weights.normalizable
      Refinement.dependent ((value : α → Carrier) ×' ∀ parameter,
        HasRealIntegral (sourceReading.kernel (encode parameter))
          (integrand parameter) (value parameter)) fun numerator =>
            Refinement.dependent
              (Core.Request.Realizer (Plan.churchRealScalarFamily environment encode) numerator.1)
              fun numeratorValue =>
                Refinement.dependent
                  (Core.Request.Realizer (Plan.churchRealScalarFamily environment encode)
                    fun parameter => (weights.mass (encode parameter)).toReal)
                  fun denominatorValue =>
                    Refinement.solved (Core.Answer.ofView
                      (Plan.familyView source environment result encode measurable)
                      (Plan.familyView_safe source environment result encode measurable _
                        modelReading.safe)
                      (realIntegralAnswer (S := Core.Answer.identitySubject _) rfl
                        (value := fun parameter =>
                          div (numerator.1 parameter) (weights.mass (encode parameter)).toReal)
                        (fun parameter => by
                          change HasRealIntegral (modelReading.kernel (encode parameter)) _ _
                          rw [FirstOrderInterpretation.kernel_promoteNormalizeOk_apply modelReading
                              sourceReading _ (weights.normalizable _)]
                          exact Probability.Measure.normalize_hasRealIntegral _ _ _
                            (weights.total (encode parameter)) (numerator.2 parameter))
                        ⟨numeratorValue.exhibit.quotient denominatorValue.exhibit,
                          fun parameter => by
                            have positive : lt zero
                                (denominatorValue.exhibit.eval (encode parameter)).val := by
                              rw [denominatorValue.realization parameter]
                              exact (NNReal.zero_lt_iff_ne_zero _).mpr
                                (weights.positive (encode parameter))
                            show ((numeratorValue.exhibit.quotient denominatorValue.exhibit).eval
                                (encode parameter)).val = _
                            rw [Plan.ChurchValue.quotient_eval _ _ _ positive,
                              numeratorValue.realization parameter,
                              denominatorValue.realization parameter]⟩))

end Plans

end RePPL.Inference.Exact.Tools

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
