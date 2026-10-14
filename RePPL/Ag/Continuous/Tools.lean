import RePPL.Ag.Continuous.Attempt
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Continuous.Weighting
import RePPL.Ch.Semantics.Retry
import RePPL.Ch.Semantics.Loop
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Rejection
import Problib.Measure.Integral.Density.Basic
import Problib.Measure.Integral.Lebesgue.Transport
import Problib.Measure.Integral.Real
import Problib.Measure.Normalization
import Problib.Measure.Normalization.Integral
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Tools: derived theorems that turn one request into another.

A plan in RePPL/Ag/Continuous/Plan.lean leaves a hole when the source does not
already denote what was asked. A tool fills such a hole by producing a
different program together with the certificate relating the two laws. Every
tool here delivers Church code and states its certificate as an equation
between exact measures.

`rejection` is the first. Its site is a `normalize` source, which no generative
program denotes directly, and its answer is a budgeted attempt: a program that
returns either explicit exhaustion or a sample. The retry law in
RePPL/Ch/Semantics/Retry.lean supplies all three parts of the contract. The
attempt's conditional law is the normalized accepted measure of one attempt,
which is independent of the budget. Exhaustion has exactly the geometric mass
of repeated rejection. Acceptance is positive, which is what makes the
conditional law defined at all.

What the tool does not supply is that one attempt accepts with the requested
law. That is the rejection argument itself, and it is a premise of the tool,
named and open rather than admitted.

`importance` is the second. A proposal and the scored model's density against
it give a probability draw with a weight. Positive finite scored mass makes
this a form of the normalized model's sampling request: proper weighting up to a
constant. The properly weighted certificate is a change of measure.

`quotientRule` is the third. Its site is an expectation under `normalize`,
where the law is given as a quotient and neither half of that quotient is what
the request asked for. The tool splits the request into two unnormalized ones,
the numerator and the mass, and joins their delivered values with `.real`
division, which the value language has. Its premise is that the mass is
positive: that is the same fact `normalize` needs, written as a number rather
than as an existence claim.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference
open Ch Ch.Semantics

variable {α : Type} {source : Space α}

section Rejection

variable {context : Ctx} {ty : Ty}

/-- The rejection mass of one attempt, as the retry law reads it. -/
@[trust_claim] noncomputable abbrev attemptRejection {environment : FirstOrderContext context}
    (result : FirstOrder ty) {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context) : ENNReal :=
  Interpretation.retryWeight result interpretation input

/-- The accepted submeasure of one attempt. -/
@[trust_claim] noncomputable abbrev attemptAcceptance {environment : FirstOrderContext context}
    (result : FirstOrder ty) {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    Kernel environment.space result.space :=
  Interpretation.retryAccepted result interpretation

/-- Normalizing one attempt's accepted measure needs only positive acceptance:
an attempt is a probability kernel, so its accepted mass is already finite. -/
@[trust_claim] theorem attempt_normalizable {environment : FirstOrderContext context}
    (result : FirstOrder ty) {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context)
    (positive : ENNReal.lt ENNReal.zero (attemptAcceptance result interpretation input Set.univ)) :
    Measure.IsNormalizable (attemptAcceptance result interpretation input) :=
  Kernel.retry_exit_normalizable (Interpretation.retryWeight result interpretation)
    (Interpretation.retryWeight_measurable result interpretation)
    (Interpretation.retryAccepted result interpretation)
    (Interpretation.retry_conservative result interpretation) input positive

/-- One attempt's accepted submeasure reads only the attempt's kernel, so
every interpretation of the attempt gives the same one. -/
@[trust_claim] theorem attemptAcceptance_eq {environment : FirstOrderContext context}
    (result : FirstOrder ty) {attempt : context ⊢ Prob (Option ty)}
    (left right : Interpretation environment (.sum .unit result) attempt) :
    attemptAcceptance result left = attemptAcceptance result right := by
  simp only [attemptAcceptance, Interpretation.retryAccepted, Interpretation.unique left right]

/-- The same holds for one attempt's rejection mass. -/
@[trust_claim] theorem attemptRejection_eq {environment : FirstOrderContext context}
    (result : FirstOrder ty) {attempt : context ⊢ Prob (Option ty)}
    (left right : Interpretation environment (.sum .unit result) attempt) :
    attemptRejection result left = attemptRejection result right := by
  funext input
  simp only [attemptRejection, Interpretation.retryWeight, Interpretation.unique left right]

/-- What a caller must know about one attempt before `rejection` retries it,
at each of a family's encoded parameters. The first two fields are the
rejection argument: acceptance is possible, and conditioning on it has the
requested law. The third is the budget's worth: the geometric exhaustion mass
of the chosen number of attempts meets the bound the request asks for. Nothing
here is admitted, nothing is asked at an input no parameter encodes, and
nothing is about the retried program, which is what the tool derives. -/
structure RejectionEvidence {environment : FirstOrderContext context}
    (result : FirstOrder ty) (target : Kernel environment.space result.space)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (bound : Env base context → ENNReal) (encode : α → Env base context) :
    Type where
  accepts : ∀ parameter, ENNReal.lt ENNReal.zero
    (attemptAcceptance result interpretation (encode parameter) Set.univ)
  conditional : ∀ parameter,
    Measure.normalize (attemptAcceptance result interpretation (encode parameter))
      (attempt_normalizable result interpretation (encode parameter) (accepts parameter)) =
      target (encode parameter)
  exhaustion : ∀ parameter, ENNReal.le
    (ENNReal.pow
      (attemptRejection result interpretation (encode parameter)) (count + 1))
    (bound (encode parameter))

/-- Retrying a certified attempt satisfies the budgeted attempt contract at a
family's encoded parameters. The conditional law is the attempt's own, because
conditioning on success does not depend on how many attempts were allowed, and
exhaustion has exactly the geometric mass the retry law gives. -/
@[trust_claim] theorem rejection_law {environment : FirstOrderContext context}
    (result : FirstOrder ty) {target : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) {bound : Env base context → ENNReal}
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (evidence : RejectionEvidence result target interpretation count bound encode) :
    SamplingAttemptLaw (target.precomp encode measurable)
      (⟦Interpretation.retry result interpretation (count + 1)⟧.precomp encode measurable)
      (fun parameter => bound (encode parameter)) where
  probability parameter :=
    (Interpretation.retry result interpretation (count + 1)).probability (encode parameter)
  success parameter :=
    Interpretation.retry_success_normalizable result interpretation count (encode parameter)
      (evidence.accepts parameter)
  law parameter :=
    (Interpretation.retry_normalize_success result interpretation count (encode parameter)
      (evidence.accepts parameter)).trans (evidence.conditional parameter)
  failure parameter := by
    rw [show attemptFailure
        (⟦Interpretation.retry result interpretation (count + 1)⟧.precomp encode measurable)
        parameter =
      ⟦Interpretation.retry result interpretation (count + 1)⟧ (encode parameter)
        (Sum.elim Set.univ (fun _ => False)) from rfl,
      Interpretation.retry_exhausted result interpretation (count + 1) (encode parameter)]
    exact evidence.exhaustion parameter

/-- Rejection evidence for one interpretation of the attempt, at one kernel,
holds for any other interpretation and at any equal kernel. -/
@[trust_claim] def RejectionEvidence.transport {environment : FirstOrderContext context}
    {result : FirstOrder ty} {target other : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    {interpretation replacement : Interpretation environment (.sum .unit result) attempt}
    {count : Nat} {bound : Env base context → ENNReal} {encode : α → Env base context}
    (evidence : RejectionEvidence result target interpretation count bound encode)
    (same : target = other) :
    RejectionEvidence result other replacement count bound encode where
  accepts parameter := by
    rw [attemptAcceptance_eq result replacement interpretation]
    exact evidence.accepts parameter
  conditional parameter := by
    have equal : attemptAcceptance result replacement (encode parameter) =
        attemptAcceptance result interpretation (encode parameter) := by
      rw [attemptAcceptance_eq result replacement interpretation]
    rw [← same, ← evidence.conditional parameter]
    exact Measure.normalize_congr equal _ _
  exhaustion parameter := by
    rw [attemptRejection_eq result replacement interpretation]
    exact evidence.exhaustion parameter

/-- A budgeted attempt for a continuous model, delivered as Church code. The
answer's source is the model, and its exhibit is the retried attempt. -/
abbrev ChurchAttemptAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) (bound : α → ENNReal) :=
  Answer (churchLawSubject context .prob ty)
    ((qualify (sampleRequest
      (churchFamily source environment result .prob encode measurable))
      (churchFamily source environment (.sum .unit result) .prob encode measurable)
      (attemptBounded bound)).pullback
      (familyView source environment result encode measurable))
    program

/-- `rejection`, as a plan. Its premises are the model's interpretation, one
attempt's interpretation, and the rejection argument for that attempt. What it
returns is the retried attempt with the budgeted contract proved: the
conditional law of the model, positive acceptance at every parameter, and
exhaustion within the requested bound.

The budget is `count + 1`, because conditioning on success is defined only when
at least one attempt runs. -/
@[trust_claim] def rejectionPlan (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) (attempt : context ⊢ Prob (Option ty))
    (count : Nat) (bound : Env base context → ENNReal) :
    Refinement (ChurchAttemptAnswer source environment result encode measurable program
      (fun parameter => bound (encode parameter))) :=
  Refinement.dependent (Nonempty (Interpretation environment result program)) fun model =>
    Refinement.dependent (Nonempty (Interpretation environment (.sum .unit result) attempt))
      fun interpretation =>
        Refinement.dependent
            (RejectionEvidence result ⟦chosen model⟧ (chosen interpretation) count bound encode)
            fun evidence =>
          Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
              (lawFamilyDenotation source environment result encode measurable (chosen model))
              (samplingAttemptAnswer
            rfl
            (rejection_law result (chosen interpretation) count encode measurable evidence)
            ⟨Code.retry attempt (count + 1),
              ⟨Interpretation.retry result (chosen interpretation) (count + 1), rfl⟩⟩))

/-- Build the exhaustion field from a ceiling on one attempt's rejection mass.
A caller who knows that acceptance is at least the evidence over its supremum
bound knows this ceiling, and the geometric bound follows from it alone. -/
@[trust_claim] noncomputable def RejectionEvidence.ofRejectionCeiling
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    {interpretation : Interpretation environment (.sum .unit result) attempt} (count : Nat)
    (ceiling : Env base context → ENNReal) {encode : α → Env base context}
    (accepts : ∀ parameter, ENNReal.lt ENNReal.zero
      (attemptAcceptance result interpretation (encode parameter) Set.univ))
    (conditional : ∀ parameter,
      Measure.normalize (attemptAcceptance result interpretation (encode parameter))
        (attempt_normalizable result interpretation (encode parameter) (accepts parameter)) =
        target (encode parameter))
    (rejects : ∀ parameter, ENNReal.le
      (attemptRejection result interpretation (encode parameter)) (ceiling (encode parameter))) :
    RejectionEvidence result target interpretation count
      (fun input => ENNReal.pow (ceiling input) (count + 1)) encode where
  accepts := accepts
  conditional := conditional
  exhaustion parameter := ENNReal.pow_le_pow (rejects parameter) (count + 1)

end Rejection

/-! ### The public delivery is the loop

A budget belongs to lowering, not to the law. What a caller asked for at a
`normalize` hole was a sampler, and the program that answers it is
`Code.loop attempt`: the same attempt retried without a count, returning only a
payload. Its law is the model's exactly, so the answer is an ordinary
`ChurchSampleAnswer` with no exhaustion term in it. The counted retry stays
beside it as the internal attempt answer, where the exhaustion bound is the
statement a budget makes.
-/

/-- A loop argument proves positive acceptance at every input and identifies
the law obtained by conditioning one successful attempt. -/
@[trust_claim] structure LoopEvidence {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (target : Kernel environment.space result.space)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) : Type where
  ready : Meaning.LoopReady result interpretation.meaning
  conditional : ∀ input
    (accepts : ENNReal.lt ENNReal.zero (attemptAcceptance result interpretation input Set.univ)),
    Measure.normalize (attemptAcceptance result interpretation input)
      (attempt_normalizable result interpretation input accepts) = target input

/-- The loop denotes the model's law at every input. Every positive budget
carries that law once conditioned on success. -/
@[trust_claim] theorem loop_law {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) {target : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true)
    (evidence : LoopEvidence result target interpretation) :
    ⟦Interpretation.loop result interpretation admitted evidence.ready⟧ = target := by
  apply Kernel.ext
  intro input
  have accepts := evidence.ready input
  exact (Interpretation.normalize_retry_eq_loop result interpretation admitted
      evidence.ready 0 input accepts).symm.trans
    ((Interpretation.retry_normalize_success result interpretation 0 input accepts).trans
      (evidence.conditional input accepts))

/-- Loop evidence for one interpretation of the attempt, at one kernel, holds
for any other interpretation and at any equal kernel. -/
@[trust_claim] theorem LoopEvidence.ready_transport {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    {interpretation replacement : Interpretation environment (.sum .unit result) attempt}
    (ready : Meaning.LoopReady result interpretation.meaning) :
    Meaning.LoopReady result replacement.meaning := by
  unfold Meaning.LoopReady Meaning.accepting Meaning.attemptAccepted at *
  rw [Interpretation.unique replacement interpretation]
  exact ready

@[trust_claim] def LoopEvidence.transport {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {target other : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    {interpretation replacement : Interpretation environment (.sum .unit result) attempt}
    (evidence : LoopEvidence result target interpretation) (same : target = other) :
    LoopEvidence result other replacement where
  ready := LoopEvidence.ready_transport result evidence.ready
  conditional input accepts := by
    have accepted : ENNReal.lt ENNReal.zero
        (attemptAcceptance result interpretation input Set.univ) := by
      rw [attemptAcceptance_eq result interpretation replacement]
      exact accepts
    have equal : attemptAcceptance result replacement input =
        attemptAcceptance result interpretation input := by
      rw [attemptAcceptance_eq result replacement interpretation]
    rw [← same, ← evidence.conditional input accepted]
    exact Measure.normalize_congr equal _ _

/-- The delivery a `normalize` hole takes: the loop program with its law. The
interpretation and the evidence only prove the law, so they never reach
compiled code. -/
@[macro_inline, trust_claim] def loopDelivery {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {target : Kernel environment.space result.space}
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true)
    (evidence : LoopEvidence result target interpretation) :
    Deliverable environment result .prob target :=
  ⟨Code.loop attempt, Interpretation.loop result interpretation admitted evidence.ready,
    loop_law result interpretation admitted evidence⟩

/-- `rejection` at a sampling request. The answer is the ordinary sampling
answer: its exhibit is the loop, and nothing in it names a budget. -/
@[trust_claim] def loopPlan (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) (attempt : context ⊢ Prob (Option ty))
    (admitted : attempt.admitted = true) :
    Refinement (ChurchSampleAnswer source environment result encode measurable program) :=
  Refinement.dependent (Nonempty (Interpretation environment result program)) fun model =>
    Refinement.dependent (Nonempty (Interpretation environment (.sum .unit result) attempt))
      fun interpretation =>
        Refinement.dependent (LoopEvidence result ⟦chosen model⟧ (chosen interpretation))
          fun evidence =>
            Refinement.solved (churchSampleAnswer source environment result encode measurable
              (chosen model)
              ((loopDelivery result (chosen interpretation) admitted evidence).restrict
                encode measurable))

/-! ### Rejection from a bound

A caller who can bound a real weight need not write the attempt. The model
`normalize (condition proposal (toNNReal weight))` with a `ChurchBound` on
`weight` has one: `Code.boundedAttempt` draws from the proposal and accepts
when a Uniform draw falls below `weight / bound`. Its evidence is proved here
from the bound, so what is left is the bound itself, the proposal's
interpretation, and that the proposal is admitted Church code.
-/

/-- A bound on a real Church weight: a pure real value at the caller's
environment, positive, and at least the weight at every draw. The weight's own
evidence rides along, because the synthesized attempt reads the weight. -/
@[trust_claim] structure ChurchBound {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (weight : (context, ty) ⊢ ℝ) : Type where
  weight_pure : Pure weight
  weight_measurable :
    ValueMeasurable (FirstOrderContext.cons result environment) .real weight weight_pure
  bound : context ⊢ ℝ
  bound_pure : Pure bound
  bound_measurable : ValueMeasurable environment .real bound bound_pure
  positive : ∀ input, lt zero (bound.eval base bound_pure input)
  dominates : ∀ input sampled,
    le (weight.eval base weight_pure (sampled, input)) (bound.eval base bound_pure input)

namespace ChurchBound

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}

/-- The attempt a bound synthesizes. -/
@[trust_claim] noncomputable abbrev attempt (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal) :
    Interpretation environment (.sum .unit result)
      (Code.boundedAttempt proposal weight bound.bound) :=
  Interpretation.boundedAttempt proposalInterpretation bound.weight_measurable
    bound.bound_measurable

/-- The conditioned model the bound is about, before normalization. -/
@[trust_claim] noncomputable abbrev conditioned (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal) :
    Interpretation environment result (Code.condition proposal (.toNNReal weight)) :=
  proposalInterpretation.condition (.toNNReal weight)
    (ValueMeasurable.toNNReal bound.weight_measurable)

/-- One attempt's rejection mass: one less the model's evidence over the bound. -/
@[trust_claim] noncomputable def rejection (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (input : Env base context) : ENNReal :=
  ENNReal.sub ENNReal.one
    (ENNReal.mul (ENNReal.ofReal (inverse (bound.bound.eval base bound.bound_pure input)))
      (⟦bound.conditioned proposalInterpretation⟧ input Set.univ))

/-- One attempt's acceptance mass is the model's evidence over the bound. -/
@[trust_claim] theorem acceptance_mass (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (input : Env base context) :
    attemptAcceptance result (bound.attempt proposalInterpretation) input Set.univ =
      ENNReal.mul (ENNReal.ofReal (inverse (bound.bound.eval base bound.bound_pure input)))
        (⟦bound.conditioned proposalInterpretation⟧ input Set.univ) := by
  rw [attemptAcceptance, Interpretation.boundedAttempt_accepted_condition _ _ _ input
    (bound.positive input) (bound.dominates input),
    Measure.smul_apply_measurable _ _ (Space.univ _)]

/-- The attempt accepts exactly where the model is normalizable. The bound is
positive and finite, so scaling by its inverse keeps the evidence's mass away
from zero and from infinity alike. -/
@[trust_claim] theorem accepts_iff (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (input : Env base context) :
    ENNReal.lt ENNReal.zero
        (attemptAcceptance result (bound.attempt proposalInterpretation) input Set.univ) ↔
      Measure.IsNormalizable (⟦bound.conditioned proposalInterpretation⟧ input) := by
  have scale : ENNReal.ofReal (inverse (bound.bound.eval base bound.bound_pure input)) ≠
      ENNReal.zero := fun scaleZero =>
    (inverse_of_positive_positive (bound.positive input)).right
      (ENNReal.ofReal_eq_zero_iff.mp scaleZero)
  constructor
  · intro accepts
    have finite := (attempt_normalizable result (bound.attempt proposalInterpretation) input
      accepts).finite.univ_finite
    rw [acceptance_mass] at accepts finite
    refine ⟨⟨ENNReal.finite_iff_ne_top.mpr fun top => ?_⟩, fun zero => ?_⟩
    · rw [top, ENNReal.mul_top_of_ne_zero scale] at finite
      exact ENNReal.finite_iff_ne_top.mp finite rfl
    · rw [zero, ENNReal.mul_zero] at accepts
      exact ENNReal.zero_lt_iff_ne_zero.mp accepts rfl
  · intro defined
    rw [acceptance_mass]
    apply ENNReal.zero_lt_iff_ne_zero.mpr
    intro zero
    rcases ENNReal.mul_eq_zero_iff.mp zero with scaleZero | massZero
    · exact scale scaleZero
    · exact defined.nonzero massZero

/-- Conditioning a successful synthesized attempt divides out the bound. -/
@[trust_claim] theorem conditionalLaw (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (model : Interpretation environment result
      (.normalize (Code.condition proposal (.toNNReal weight))))
    (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero
      (attemptAcceptance result (bound.attempt proposalInterpretation) input Set.univ)) :
    Measure.normalize
      (attemptAcceptance result (bound.attempt proposalInterpretation) input)
      (attempt_normalizable result (bound.attempt proposalInterpretation) input accepts) =
        ⟦model⟧ input := by
    obtain ⟨ready, modelKernel⟩ :=
      Interpretation.normalize_inversion model (bound.conditioned proposalInterpretation)
    change _ = model.meaning.kernel input
    refine Eq.trans ?_ (congrArg (fun kernel => kernel input) modelKernel).symm
    refine Eq.trans ?_ (Meaning.normalize_apply _ ready input).symm
    apply Measure.normalize_eq_of_smul_eq
    rw [Interpretation.boundedAttempt_accepted_condition _ _ _ input
      (bound.positive input) (bound.dominates input),
      Measure.smul_apply_measurable _ _ (Space.univ _), ← Measure.smul_smul,
      Measure.smul_normalize]

/-- A synthesized unbounded loop needs normalization at every input. -/
@[trust_claim] noncomputable def evidence (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (model : Interpretation environment result
      (.normalize (Code.condition proposal (.toNNReal weight))))
    (defined : ∀ input,
      Measure.IsNormalizable (⟦bound.conditioned proposalInterpretation⟧ input)) :
    LoopEvidence result ⟦model⟧ (bound.attempt proposalInterpretation) where
  ready := fun input => (bound.accepts_iff proposalInterpretation input).mpr (defined input)
  conditional input accepts := bound.conditionalLaw proposalInterpretation model input accepts

/-- The counted rejection argument for the synthesized attempt, at a family's
encoded parameters. There the model is normalizable, which is where the attempt
accepts. Rejection is what acceptance leaves. -/
@[trust_claim] noncomputable def rejectionEvidence (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal)
    (model : Interpretation environment result
      (.normalize (Code.condition proposal (.toNNReal weight))))
    (encode : α → Env base context)
    (defined : ∀ parameter,
      Measure.IsNormalizable (⟦bound.conditioned proposalInterpretation⟧ (encode parameter)))
    (count : Nat) :
    RejectionEvidence result ⟦model⟧ (bound.attempt proposalInterpretation) count
      (fun input => ENNReal.pow
        (bound.rejection proposalInterpretation input) (count + 1)) encode :=
  RejectionEvidence.ofRejectionCeiling count _
    (fun parameter => (bound.accepts_iff proposalInterpretation _).mpr (defined parameter))
    (fun parameter => bound.conditionalLaw proposalInterpretation model _
      ((bound.accepts_iff proposalInterpretation _).mpr (defined parameter)))
    (fun parameter => by
      rw [attemptRejection, Interpretation.boundedAttempt_rejection _ _ _ _
        (bound.positive _) (bound.dominates _)]
      exact ENNReal.le_refl _)

end ChurchBound

/-- `rejection` from a bound, at a `normalize` delivery. The delivery is the
loop over the synthesized attempt. The premises are the bound, which a
`@[church]` bound supplies, the proposal's interpretation, and that the
proposal is admitted, so the loop may run it, and normalizability of the
conditioned model at every input. -/
@[trust_claim] def boundedPlan {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}
    (model : Nonempty (Interpretation environment result
      (.normalize (Code.condition proposal (.toNNReal weight))))) :
    Refinement (Deliverable environment result .prob ⟦chosen model⟧) :=
  Refinement.dependent (ChurchBound environment result weight) fun bound =>
    Refinement.dependent (Nonempty (Interpretation environment result proposal))
      fun proposalInterpretation =>
        Refinement.dependent (proposal.admitted = true) fun admitted =>
          Refinement.dependent
            (∀ input, Measure.IsNormalizable
              (⟦bound.conditioned (chosen proposalInterpretation)⟧ input)) fun defined =>
            Refinement.solved (loopDelivery result (bound.attempt (chosen proposalInterpretation))
              (Code.boundedAttempt_admitted result.total admitted bound.weight_pure
                bound.bound_pure)
              (bound.evidence (chosen proposalInterpretation) (chosen model) defined))

/-- The counted retry of the synthesized attempt, as the internal attempt
answer. Its exhaustion bound is geometric in the rejection mass the bound
determines, `(1 - Z / M) ^ (count + 1)` for evidence `Z` and bound `M`. -/
@[trust_claim] def boundedRejectionPlan (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {proposal : context ⊢ Prob ty} {weight : (context, ty) ⊢ ℝ}
    (bound : ChurchBound environment result weight)
    (proposalInterpretation : Interpretation environment result proposal) (count : Nat) :
    Refinement (ChurchAttemptAnswer source environment result encode measurable
      (.normalize (Code.condition proposal (.toNNReal weight)))
      (fun parameter => ENNReal.pow
        (bound.rejection proposalInterpretation (encode parameter)) (count + 1))) :=
  Refinement.dependent (Nonempty (Interpretation environment result
      (.normalize (Code.condition proposal (.toNNReal weight))))) fun model =>
    Refinement.dependent (∀ parameter,
        Measure.IsNormalizable (⟦bound.conditioned proposalInterpretation⟧ (encode parameter)))
      fun defined =>
        Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
              (lawFamilyDenotation source environment result encode measurable (chosen model))
              (samplingAttemptAnswer
          rfl
          (rejection_law result (bound.attempt proposalInterpretation) count encode measurable
            (bound.rejectionEvidence proposalInterpretation (chosen model) encode defined count))
          ⟨Code.retry (Code.boundedAttempt proposal weight bound.bound) (count + 1),
            ⟨Interpretation.retry result (bound.attempt proposalInterpretation) (count + 1),
              rfl⟩⟩))

/-! ### Importance

A proposal a caller can draw from and a density of the scored law against it
give a properly weighted draw. The draw keeps the proposal's law; its weight
reconstructs the scored measure, whose mass scales the normalized target.
-/

/-- The program a weighted sampler delivers: draw from the proposal, and pair
the draw with the density read at that draw. -/
@[trust_claim] def weightedProgram {context : Ctx} {ty : Ty} (proposal : context ⊢ Prob ty)
    (density : (context, ty) ⊢ ℝ≥0) : context ⊢ Prob (ty × ℝ≥0) :=
  .bind proposal (.ret (.pair (.var .head) density))

/-- Reading a delivered density at a fixed parameter environment. -/
@[trust_claim] theorem density_value_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) :
    MeasurableMap result.space weightSpace (fun point => density.eval (point, input)) :=
  MeasurableMap.comp density.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity result.space)
      (MeasurableMap.constant result.space environment.space input))

/-- Pairing each draw with the density read at it. -/
@[trust_claim] theorem weighted_pair_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) :
    MeasurableMap result.space (Space.product result.space weightSpace)
      (fun point => (point, density.eval (point, input))) :=
  Space.pair_measurable (MeasurableMap.identity result.space)
    (density_value_measurable environment result density input)

/-- The interpretation of the delivered program. -/
@[trust_claim] noncomputable def weightedInterpretation {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    Interpretation environment (.product result .nnreal)
      (weightedProgram proposal density.value) :=
  proposalInterpretation.bind
    (Interpretation.ret (.pair (.var .head) density.value)
      (ValueMeasurable.pair (ValueMeasurable.var (FirstOrderContext.cons result environment) .head)
        density.evidence.measurable))

/-- What the delivered program denotes: the proposal's law, pushed onto pairs
by reading the density at each draw. -/
@[trust_claim] theorem weighted_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) :
    ⟦weightedInterpretation proposalInterpretation density⟧ input =
      (⟦proposalInterpretation⟧ input).map (fun point => (point, density.eval (point, input)))
        (weighted_pair_measurable environment result density input) :=
  Interpretation.bind_ret_apply proposalInterpretation (.pair (.var .head) density.value)
    (ValueMeasurable.pair (ValueMeasurable.var (FirstOrderContext.cons result environment) .head)
      density.evidence.measurable) input

/-- A weighted sampler for a continuous model, delivered as Church code. The
program draws a pair: a value and the weight carried with it. -/
abbrev ChurchWeightedUpToConstantAnswer (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) :=
  Answer (churchLawSubject context .prob ty)
    ((qualify (sampleRequest (churchFamily source environment result .prob encode measurable))
      (churchFamily source environment (.product result .nnreal) .prob encode measurable)
      weightedUpToConstant).pullback
      (familyView source environment result encode measurable))
    (.normalize scored)

/-- `importance`: the proposal's draw carries the target's mass on its weight. -/
@[trust_claim] theorem importance_law (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {grade : Grade} {program : Code context grade ty} {proposal : context ⊢ Prob ty}
    (model : Interpretation environment result program)
    (proposalInterpretation : Interpretation environment result proposal)
    (derivative : Kernel.RadonNikodymDerivative (⟦model⟧.precomp encode measurable)
      (⟦proposalInterpretation⟧.precomp encode measurable))
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (reads : ∀ parameter point,
      ENNReal.finite (density.eval (point, encode parameter)) = derivative.density parameter point) :
    WeightedSampleLaw (⟦model⟧.precomp encode measurable)
      (⟦weightedInterpretation proposalInterpretation density⟧.precomp encode measurable) := by
  intro parameter
  have reconstruct := derivative.reconstruct parameter
  rw [Kernel.precomp_apply, Kernel.precomp_apply] at reconstruct
  rw [Kernel.precomp_apply, Kernel.precomp_apply, weighted_apply]
  refine importance_weighted (proposalInterpretation.probability (encode parameter))
    (density_value_measurable environment result density (encode parameter)) ?_
  rw [show (fun point => ENNReal.finite (density.eval (point, encode parameter))) =
      derivative.density parameter from funext (reads parameter)]
  exact reconstruct

/-- The importance plan for a normalized scored source. Its premises name the
scored and normalized interpretations, positive finite mass at the encoded
parameters, a proposal, and the pointwise density of the scored law against
that proposal. -/
@[trust_claim] def importancePlan (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (proposal : context ⊢ Prob ty) :
    Refinement (ChurchWeightedUpToConstantAnswer source environment result encode measurable scored) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
      Refinement.dependent (Nonempty (Interpretation environment result scored))
        fun scoredInterpretation =>
          Refinement.dependent
              (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
            fun mass =>
              Refinement.dependent (Nonempty (Interpretation environment result proposal))
                fun proposalInterpretation =>
                  Refinement.dependent
                      (Kernel.RadonNikodymDerivative
                        (⟦chosen scoredInterpretation⟧.precomp encode measurable)
                        (⟦chosen proposalInterpretation⟧.precomp encode measurable))
                    fun derivative =>
                      Refinement.dependent
                          (Realizer (churchDensityFamily environment result encode)
                            derivative.density)
                        fun implementation =>
                          let properlyWeighted := importance_law source environment result encode
                            measurable (chosen scoredInterpretation)
                            (chosen proposalInterpretation) derivative
                            implementation.exhibit implementation.realization
                          Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
              (lawFamilyDenotation source environment result encode measurable
                              (chosen model))
              (Answer.ofGuarantee
                            (anchor := sampleRequest
                              (churchFamily source environment result .prob encode measurable))
                            (interface := churchFamily source environment
                              (.product result .nnreal) .prob encode measurable)
                            (g := weightedUpToConstant)
                            rfl
                            (exact := ⟦chosen model⟧.precomp encode measurable)
                            (candidate := ⟦weightedInterpretation
                              (chosen proposalInterpretation) implementation.exhibit⟧.precomp
                                encode measurable)
                            ⟨rfl, fun parameter => (chosen model).probability (encode parameter)⟩
                            (weightedUpToConstant_of_properlyWeighted
                              (⟦chosen scoredInterpretation⟧.precomp encode measurable)
                              (⟦chosen model⟧.precomp encode measurable)
                              (⟦weightedInterpretation
                                (chosen proposalInterpretation) implementation.exhibit⟧.precomp
                                  encode measurable) properlyWeighted mass
                              (fun parameter => by
                                obtain ⟨ready, equal⟩ := Interpretation.normalize_inversion
                                  (chosen model) (chosen scoredInterpretation)
                                have defined : Measure.IsNormalizable
                                    (⟦chosen scoredInterpretation⟧ (encode parameter)) := by
                                  rw [← Kernel.precomp_apply]
                                  exact mass.normalizable parameter
                                calc
                                  (⟦chosen model⟧.precomp encode measurable) parameter =
                                      ⟦chosen model⟧ (encode parameter) :=
                                    Kernel.precomp_apply _ _ _ _
                                  _ = ⟦(chosen scoredInterpretation).normalize ready⟧
                                      (encode parameter) :=
                                    congrArg (fun kernel : Kernel environment.space result.space =>
                                      kernel (encode parameter)) equal
                                  _ = Measure.normalize
                                      (⟦chosen scoredInterpretation⟧ (encode parameter))
                                      defined :=
                                    Meaning.normalize_apply
                                      (chosen scoredInterpretation).meaning ready
                                      (encode parameter)
                                  _ = Measure.normalize
                                      ((⟦chosen scoredInterpretation⟧.precomp encode measurable)
                                        parameter) (mass.normalizable parameter) := by
                                    exact Measure.normalize_congr
                                      (Kernel.precomp_apply _ _ _ _).symm
                                      defined (mass.normalizable parameter)))
                            ⟨weightedProgram proposal implementation.exhibit.value,
                              ⟨weightedInterpretation
                                (chosen proposalInterpretation) implementation.exhibit, rfl⟩⟩))

/-! ### The quotient rule

An expectation under `normalize` is a quotient of two unnormalized
expectations. Both halves are requests the caller can already make of the
unnormalized source, and the value language divides at `.real`, so the answer
is Church code and not a Lean function.
-/

/-- The unnormalized mass of a source, with the positivity that makes the
quotient defined. It is the `normalize` premise written as a number: a
normalizable measure is exactly one whose total mass is finite and nonzero. -/
@[trust_claim] structure UnnormalizedMass {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {unnormalized : context ⊢ Measure ty}
    (sourceInterpretation : Interpretation environment result unnormalized) : Type where
  mass : Env base context → NNReal
  total : ∀ input, ⟦sourceInterpretation⟧ input Set.univ = ENNReal.finite (mass input)
  positive : ∀ input, mass input ≠ NNReal.zero

/-- Positive finite mass is normalizability, so the `normalize` node's own
premise comes from the denominator rather than beside it. -/
@[trust_claim] theorem UnnormalizedMass.normalizable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {unnormalized : context ⊢ Measure ty}
    {sourceInterpretation : Interpretation environment result unnormalized}
    (weights : UnnormalizedMass sourceInterpretation) (input : Env base context) :
    Measure.IsNormalizable (⟦sourceInterpretation⟧ input) :=
  .of_finite_mass (weights.total input) (weights.positive input)

/-- The mass of one interpretation of the source is the mass of any other. -/
@[trust_claim] def UnnormalizedMass.transport {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {unnormalized : context ⊢ Measure ty}
    {sourceInterpretation replacement : Interpretation environment result unnormalized}
    (weights : UnnormalizedMass sourceInterpretation) : UnnormalizedMass replacement where
  mass := weights.mass
  total input := by
    rw [show ⟦replacement⟧ = ⟦sourceInterpretation⟧ from
      Interpretation.unique replacement sourceInterpretation]
    exact weights.total input
  positive := weights.positive

/-- `quotientRule`: an expectation under `normalize` is the unnormalized
expectation over the unnormalized mass. The third and fourth premises are the
numerator request on the unnormalized source and its delivery; the second and
fifth are the denominator and its delivery. -/
@[trust_claim] def quotientPlan (source : Space α) {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (unnormalized : context ⊢ Measure ty)
    (integrand : α → ty.denote base → Carrier) :
    Refinement (ChurchRealIntegralAnswer source environment result encode measurable .prob
      (.normalize unnormalized) integrand) :=
  Refinement.dependent (Nonempty (Interpretation environment result unnormalized))
      fun sourceInterpretation =>
    Refinement.dependent (UnnormalizedMass (chosen sourceInterpretation)) fun weights =>
      Refinement.dependent
          ((value : α → Carrier) ×' ∀ parameter,
            HasRealIntegral (⟦chosen sourceInterpretation⟧ (encode parameter))
              (integrand parameter) (value parameter))
        fun numerator =>
          Refinement.dependent
              (Realizer (churchRealScalarFamily environment encode) numerator.1)
            fun numeratorValue =>
              Refinement.dependent
                  (Realizer (churchRealScalarFamily environment encode)
                    fun parameter => (weights.mass (encode parameter)).toReal)
                fun denominatorValue =>
                  Refinement.solved (Answer.ofView
                    (familyView source environment result encode measurable)
                    (lawFamilyDenotation source environment result encode measurable
                      ((chosen sourceInterpretation).normalize weights.normalizable))
                    (realIntegralAnswer (S := identitySubject _) rfl
                    (value := fun parameter =>
                      div (numerator.1 parameter) (weights.mass (encode parameter)).toReal)
                    (fun parameter => by
                      show HasRealIntegral
                        (((chosen sourceInterpretation).meaning.normalize
                          weights.normalizable).kernel (encode parameter)) _ _
                      rw [Meaning.normalize_apply (chosen sourceInterpretation).meaning _
                        (encode parameter)]
                      exact Problib.Measure.normalize_hasRealIntegral _ _ _ (weights.total (encode parameter))
                        (numerator.2 parameter))
                    ⟨⟨.realDiv numeratorValue.exhibit.value denominatorValue.exhibit.value,
                        ⟨_, ValueMeasurable.realDiv numeratorValue.exhibit.evidence.measurable
                            denominatorValue.exhibit.evidence.measurable⟩⟩,
                      fun parameter => (by
                        show base.realDiv (numeratorValue.exhibit.eval (encode parameter))
                            (denominatorValue.exhibit.eval (encode parameter)) =
                          div (numerator.1 parameter)
                            (weights.mass (encode parameter)).toReal
                        rw [numeratorValue.realization parameter,
                          denominatorValue.realization parameter]
                        rfl)⟩))

end RePPL.Ag.Continuous
