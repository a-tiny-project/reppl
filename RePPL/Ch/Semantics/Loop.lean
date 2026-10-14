import RePPL.Ch.Semantics.Retry
import Problib.Measure.Kernel.Rejection.Necessity
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-! # The guarded loop as the limit of counted retries

`Code.retry attempt count` runs at most `count` attempts and reports exhaustion.
`Code.loop attempt` is the same program with the counted continuation replaced
by the thunk `recur` binds, so its size no longer grows with a budget. This
module gives that program its kernel: the supremum of the counted retries,
restricted to the accepted summand.

The supremum is a probability measure when the attempt accepts at every
captured parameter. If the attempt never accepts, the least kernel is zero
and cannot give a probability meaning. A finite budget returns explicit
failure. The loop equals its one-step unrolling and is its least solution.
-/

namespace RePPL.Ch.Semantics
open Problib.Measure Problib.Real

namespace Interpretation

/-- The attempt readings the loop rule uses are the retry readings. -/
theorem retryAccepted_eq_attemptAccepted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    retryAccepted result interpretation =
      Meaning.attemptAccepted result interpretation.meaning := rfl

/-- Positive acceptance at every captured parameter. -/
abbrev LoopAccepts {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) : Prop :=
  ∀ input, ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)

/-- The loop kernel is s-finite: it is a countable sum of finite kernels. -/
@[trust_claim] noncomputable def loopKernelSFinite {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    Kernel.IsSFinite (Meaning.loopKernel result interpretation.meaning) :=
  Kernel.IsSFinite.loop
    (Kernel.retry_isFinite (retryWeight result interpretation)
      (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
      (retry_conservative result interpretation)).1.toSFinite
    (Kernel.retry_isFinite (retryWeight result interpretation)
      (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
      (retry_conservative result interpretation)).2.toSFinite

/-- The guarded loop's least meaning sums accepted paths. Positive acceptance
and conservation make that kernel a probability at every captured parameter. -/
@[trust_claim] noncomputable def loopMeaning {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (ready : Meaning.LoopReady result interpretation.meaning) :
    Meaning environment result .prob where
  kernel := Meaning.loopKernel result interpretation.meaning
  sfinite := loopKernelSFinite result interpretation
  probability := by
    intro _ input
    exact Kernel.loop_retry_isProbability (retryWeight result interpretation)
      (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
      (retry_conservative result interpretation) input (ready input)

/-- Certify the guarded loop program. The attempt must lie in the admitted
generative fragment, which makes its reading independent of the loop rule.
The attempt must accept at every captured parameter. -/
@[trust_claim] noncomputable def loop {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning) :
    Interpretation environment result (Code.loop attempt) := by
  classical
  let attemptReading : Derivation.flat.read attempt environment (.sum .unit result)
      interpretation.meaning :=
    Derivation.transfer Derivation.flat Derivation.noLoop attempt admitted
      interpretation.derivation
  have retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
      (boundVar : Var erased ty),
      Derivation.flat.read (.ret (.var boundVar)) localEnvironment result
        (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)) := by
    intro erased localEnvironment boundVar
    exact ⟨_, ValueMeasurable.var localEnvironment boundVar, rfl⟩
  let plan := PositiveBody.recognizeRoot environment result Derivation.flat .prob
    (Code.loopBody attempt)
  let premise := PositiveBody.recognizeRootLoopBodyPremise result Derivation.flat
    attempt interpretation.meaning attemptReading retReading
  let available : Nonempty plan.Premise := ⟨premise⟩
  let selected := plan.reconstruct (Classical.choice available)
  have kernelEq : selected.leastKernel.kernel =
      Meaning.loopKernel result interpretation.meaning :=
    PositiveBody.recognizeRoot_loopBody_kernel result Derivation.flat
      Derivation.flat_functional attempt interpretation.meaning attemptReading
      (Classical.choice available)
  have selectedReady : selected.AlmostSure := by
    intro input
    change selected.leastKernel.kernel input Set.univ = ENNReal.one
    rw [kernelEq]
    exact ((loopMeaning result interpretation ready).probability rfl input).univ_eq_one
  exact ⟨loopMeaning result interpretation ready,
    Or.inl ⟨attempt, rfl, available, (fun _ => selectedReady), kernelEq.symm⟩⟩

/-- The loop is the sum over rejection counts. -/
@[trust_claim] theorem loopKernel_eq {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context)
    (_accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    (loop result interpretation admitted ready).meaning.kernel input =
      Meaning.loopKernel result interpretation.meaning input :=
  rfl

/-- The loop's law in closed form at a captured parameter where the attempt
accepts with positive mass. -/
@[trust_claim] theorem loop_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    (loop result interpretation admitted ready).meaning.kernel input =
      Measure.sum fun count => Measure.smul
        (ENNReal.pow (retryWeight result interpretation input) count)
        (retryAccepted result interpretation input) :=
  (loopKernel_eq result interpretation admitted ready input accepts).trans
    (Meaning.loopKernel_apply result interpretation.meaning input)

/-- Where the attempt never accepts, it rejects surely: its accepted
submeasure is zero and its rejection mass is one. -/
@[trust_claim] theorem rejects_surely {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context)
    (rejects : ¬ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    retryAccepted result interpretation input = Measure.zero result.space ∧
      retryWeight result interpretation input = ENNReal.one := by
  have empty : retryAccepted result interpretation input Set.univ = ENNReal.zero :=
    Classical.byContradiction fun nonzero => rejects (ENNReal.zero_lt_iff_ne_zero.mpr nonzero)
  refine ⟨(Measure.eq_zero_iff_univ_eq_zero _).mpr empty, ?_⟩
  have conserved := retry_conservative result interpretation input
  rwa [empty, ENNReal.add_zero] at conserved

/-! ### The supremum of the counted retries -/

/-- Where the attempt accepts, the loop is the supremum of the counted retries,
read on the accepted summand. Each extra attempt adds the paths that succeed at
that attempt. -/
@[trust_claim] theorem loop_eq_iSup_retry {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ))
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    (loop result interpretation admitted ready).meaning.kernel input region =
      ENNReal.iSup fun count =>
        retryAccepted result (retry result interpretation count) input region := by
  rw [loopKernel_eq result interpretation admitted ready input accepts]
  show Kernel.loop (Kernel.retry (retryWeight result interpretation)
      (retryWeight_measurable result interpretation))
      (retryAccepted result interpretation) input region = _
  rw [Kernel.loop_eq_iSup_prefixApproximant _ _ _ measurable]
  apply congrArg ENNReal.iSup
  funext count
  rw [retryAccepted_retry]

/-- Raising the budget only adds accepted paths. -/
@[trust_claim] theorem retryAccepted_monotone {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    {first second : Nat} (included : first ≤ second) (input : Env base context)
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    ENNReal.le (retryAccepted result (retry result interpretation first) input region)
      (retryAccepted result (retry result interpretation second) input region) := by
  rw [retryAccepted_retry, retryAccepted_retry]
  exact Kernel.prefixApproximant_monotone _ _ included input region measurable

/-- Where the attempt accepts, every counted retry is below the loop, so the
counted answer is never more than the loop's. -/
@[trust_claim] theorem retry_le_loop {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (count : Nat) (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ))
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    ENNReal.le (retryAccepted result (retry result interpretation count) input region)
      ((loop result interpretation admitted ready).meaning.kernel input region) := by
  rw [retryAccepted_retry, loopKernel_eq result interpretation admitted ready input accepts]
  exact Kernel.prefixApproximant_le_loop _ _ count input region measurable

/-! ### Positive acceptance is necessary -/

/-- An attempt that never accepts makes the least loop kernel zero. -/
@[trust_claim] theorem loopKernel_eq_zero {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob)
    (empty : Meaning.attemptAccepted result attempt =
      Kernel.zero environment.space result.space) :
    Meaning.loopKernel result attempt = Kernel.zero environment.space result.space := by
  rw [Meaning.loopKernel, empty]
  exact Kernel.loop_zero_exit _

/-- An attempt that does not accept at a parameter leaves the loop no mass there. -/
@[trust_claim] theorem loopKernel_univ_eq_zero {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) (input : Env base context)
    (refused : ¬Meaning.accepting result attempt input) :
    Meaning.loopKernel result attempt input Set.univ = ENNReal.zero := by
  have empty : Meaning.attemptAccepted result attempt input Set.univ = ENNReal.zero :=
    Classical.byContradiction fun nonzero =>
      refused (ENNReal.zero_lt_iff_ne_zero.mpr nonzero)
  rw [Meaning.loopKernel_apply, Measure.sum_apply _ result.space.univ]
  conv => lhs; arg 1; intro count
          rw [Measure.smul_apply_measurable _ _ result.space.univ, empty, ENNReal.mul_zero]
  exact ENNReal.tsum_zero

/-- At a guarded loop, positive acceptance at every parameter is almost-sure
termination of the recursion. -/
@[trust_claim] theorem loop_ready_iff_almost_sure_recur {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) :
    Meaning.LoopReady result interpretation.meaning ↔
      AlmostSureRecur environment result (Code.loopBody attempt) := by
  let attemptReading : Derivation.flat.read attempt environment (.sum .unit result)
      interpretation.meaning :=
    Derivation.transfer Derivation.flat Derivation.noLoop attempt admitted
      interpretation.derivation
  have kernelEq := fun premise => PositiveBody.recognizeRoot_loopBody_kernel result
    Derivation.flat Derivation.flat_functional attempt interpretation.meaning attemptReading
    premise
  constructor
  · intro ready premise input
    change ((PositiveBody.recognizeRoot environment result Derivation.flat .prob
      (Code.loopBody attempt)).reconstruct premise).leastKernel.kernel input Set.univ =
        ENNReal.one
    rw [kernelEq premise]
    exact ((loopMeaning result interpretation ready).probability rfl input).univ_eq_one
  · intro sure input
    have retReading : ∀ {erased : Ctx} (localEnvironment : FirstOrderContext erased)
        (boundVar : Var erased ty),
        Derivation.flat.read (.ret (.var boundVar)) localEnvironment result
          (Meaning.ret (.var boundVar) (ValueMeasurable.var localEnvironment boundVar)) := by
      intro erased localEnvironment boundVar
      exact ⟨_, ValueMeasurable.var localEnvironment boundVar, rfl⟩
    let premise := PositiveBody.recognizeRootLoopBodyPremise result Derivation.flat
      attempt interpretation.meaning attemptReading retReading
    have mass := sure premise input
    change ((PositiveBody.recognizeRoot environment result Derivation.flat .prob
      (Code.loopBody attempt)).reconstruct premise).leastKernel.kernel input Set.univ =
        ENNReal.one at mass
    rw [kernelEq premise] at mass
    exact Classical.byContradiction fun refused => ENNReal.one_ne_zero
      (mass.symm.trans (loopKernel_univ_eq_zero result interpretation.meaning input
        refused))

/-- Positive acceptance reads the attempt only through its kernel, so a fact
about one interpretation of the attempt holds at every other. -/
@[trust_claim] theorem loop_ready_of_accepts {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (registered : Interpretation environment (.sum .unit result) attempt)
    (accepts : LoopAccepts result registered)
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    Meaning.LoopReady result interpretation.meaning := by
  intro input
  unfold Meaning.accepting Meaning.attemptAccepted
  rw [Interpretation.unique interpretation registered]
  exact accepts input

/-! ### The fixed-point equation -/

/-- Certify one unrolling of the guarded loop. It is the successor case of
`Interpretation.retry` with the counted continuation replaced by the loop. -/
@[trust_claim] noncomputable def loopUnfoldMeaning {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning) :
    Interpretation environment result (Code.loopUnfold attempt) :=
  let extended := FirstOrderContext.cons (.sum .unit result) environment
  interpretation.bind (sumCases .unit result (.var .head) (ValueMeasurable.var extended .head)
    ((loop result interpretation admitted ready).rename (FirstOrderContext.cons .unit extended)
      (fun boundVar => .tail (.tail boundVar)))
    (ret _ (ValueMeasurable.var (FirstOrderContext.cons result extended) .head)))

/-- The unrolling runs the loop again at the original parameters on failure and
returns the payload on success. -/
theorem loopUnfold_bind_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context) :
    (loopUnfoldMeaning result interpretation admitted ready).meaning.kernel input =
      (interpretation.meaning.kernel input).bind
        (Kernel.copair
          (Kernel.const (Space.discrete Unit)
            ((loop result interpretation admitted ready).meaning.kernel input))
          (Kernel.deterministic (fun value => value) (MeasurableMap.identity result.space))) := by
  change (Meaning.bind _ _).kernel input = _
  rw [Meaning.bind_apply]
  apply congrArg (Measure.bind (interpretation.meaning.kernel input))
  apply Kernel.ext
  intro outcome
  cases outcome with
  | inl value =>
    cases value
    let shift : Renaming context (.unit :: .sum .unit ty :: context) :=
      fun boundVar => .tail (.tail boundVar)
    change (loop result interpretation admitted ready).meaning.kernel
      (shift.eval base ((), (Sum.inl (), input))) = _
    have retained : shift.eval base ((), (Sum.inl (), input)) = input := by
      apply Env.ext
      intro selected boundVar
      simp [shift, Renaming.eval, Var.get]
    rw [retained]
    rfl
  | inr value => rfl

/-- The unrolling separates rejection mass, which reruns the loop, from the
accepted submeasure, which returns its payload directly. -/
@[trust_claim] theorem loopUnfold_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context) :
    (loopUnfoldMeaning result interpretation admitted ready).meaning.kernel input =
      Measure.add
        (Measure.smul (retryWeight result interpretation input)
          ((loop result interpretation admitted ready).meaning.kernel input))
        (retryAccepted result interpretation input) := by
  rw [loopUnfold_bind_apply]
  let proposal : Measure (Space.sum (Space.discrete Unit) result.space) :=
    interpretation.meaning.kernel input
  let continuation : Measure result.space :=
    (loop result interpretation admitted ready).meaning.kernel input
  change proposal.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuation)
      (Kernel.deterministic (fun value => value) (MeasurableMap.identity result.space))) = _
  have decomposition := congrArg
    (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
      measure.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuation)
        (Kernel.deterministic (fun value => value) (MeasurableMap.identity result.space))))
    (Measure.coproduct_decomposition proposal)
  rw [← decomposition, Measure.add_bind, Measure.bind_map, Measure.bind_map,
    Kernel.copair_precomp_inl, Kernel.copair_precomp_inr,
    Measure.bind_const, Measure.bind_deterministic, Measure.map_id]
  simp only [retryWeight, retryAccepted, Kernel.comap_apply]
  rfl

/-- The guarded loop and its one-step unrolling have the same least kernel. -/
@[trust_claim] theorem loop_unfold {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning) :
    (loop result interpretation admitted ready).meaning.kernel =
      (loopUnfoldMeaning result interpretation admitted ready).meaning.kernel := by
  apply Kernel.ext
  intro input
  rw [loopUnfold_apply]
  have unfolded := congrArg (fun kernel : Kernel environment.space result.space => kernel input)
    (Kernel.loop_unfold (Kernel.retry (retryWeight result interpretation)
      (retryWeight_measurable result interpretation)) (retryAccepted result interpretation))
  rw [Kernel.add_apply, Kernel.retry_comp_apply] at unfolded
  exact unfolded.trans (Measure.add_comm _ _)

/-! ### The least solution -/

/-- The loop is below every candidate that dominates one unrolling. -/
@[trust_claim] theorem loop_least {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ))
    (candidate : Kernel environment.space result.space)
    (prefixed : ∀ (input : Env base context) (region : Set (ty.denote base)),
      result.space.Measurable region →
      ENNReal.le
        (Measure.add
          (Measure.smul (retryWeight result interpretation input) (candidate input))
          (retryAccepted result interpretation input) region)
        (candidate input region))
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    ENNReal.le ((loop result interpretation admitted ready).meaning.kernel input region)
      (candidate input region) := by
  rw [loopKernel_eq result interpretation admitted ready input accepts]
  refine Kernel.loop_least _ _ candidate ?_ input region measurable
  intro input region measurable
  have bounded := prefixed input region measurable
  rw [Measure.add_apply_measurable _ _ measurable] at bounded
  rw [Kernel.add_apply, Kernel.retry_comp_apply,
    Measure.add_apply_measurable _ _ measurable, ENNReal.add_comm]
  exact bounded

/-! ### Convergence of the counted retries -/

/-- Conditioned on success, every positive budget already carries the loop's
law exactly, at every captured parameter where the attempt accepts. The
convergence below is about the unnormalized gap, which is the mass a budget
loses to exhaustion, not about this law. -/
@[trust_claim] theorem normalize_retry_eq_loop {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (count : Nat) (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    Measure.normalize (retryAccepted result (retry result interpretation (count + 1)) input)
        (retry_success_normalizable result interpretation count input accepts) =
      (loop result interpretation admitted ready).meaning.kernel input := by
  rw [retry_normalize_success result interpretation count input accepts,
    loopKernel_eq result interpretation admitted ready input accepts]
  exact (Kernel.loop_retry_eq_normalize (retryWeight result interpretation)
    (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
    (retry_conservative result interpretation) input accepts).symm

/-- The residual mass of a budget is its exhaustion mass. -/
@[trust_claim] theorem retry_residual_mass {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    Kernel.iterate (Kernel.retry (retryWeight result interpretation)
        (retryWeight_measurable result interpretation)) count input Set.univ =
      ENNReal.pow (retryWeight result interpretation input) count := by
  rw [Kernel.retry_residual, Measure.smul_apply_measurable _ _ environment.space.univ,
    Measure.dirac_apply_univ, ENNReal.mul_one]

/-- The exact gap where the attempt accepts. Cutting the loop at a budget loses
exactly the exhaustion mass of that budget times the loop's own answer, so the
counted answer is never wrong, only short. -/
@[trust_claim] theorem loop_eq_retry_add_residual {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (count : Nat) (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ))
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    (loop result interpretation admitted ready).meaning.kernel input region =
      ENNReal.add (retryAccepted result (retry result interpretation count) input region)
        (ENNReal.mul
          (ENNReal.pow (retryWeight result interpretation input) count)
          ((loop result interpretation admitted ready).meaning.kernel input region)) := by
  have reconstruct := congrArg (fun measure : Measure result.space => measure region)
    (Kernel.retry_prefix_reconstruct (retryWeight result interpretation)
      (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
      (retry_conservative result interpretation) count input)
  rw [Measure.smul_apply_measurable _ _ measurable] at reconstruct
  have balance := Kernel.prefix_mass_eq_one
    (Kernel.retry (retryWeight result interpretation)
      (retryWeight_measurable result interpretation))
    (retryAccepted result interpretation)
    (Kernel.retry_conservative (retryWeight result interpretation)
      (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
      (retry_conservative result interpretation)) count input
  rw [retry_residual_mass result interpretation count input] at balance
  have same : Kernel.loop (Kernel.retry (retryWeight result interpretation)
        (retryWeight_measurable result interpretation))
      (retryAccepted result interpretation) input region =
        (loop result interpretation admitted ready).meaning.kernel input region := by
    rw [loopKernel_eq result interpretation admitted ready input accepts]
    rfl
  rw [same] at reconstruct
  rw [retryAccepted_retry, ← reconstruct]
  simp only [ENNReal.mul_comm _
    ((loop result interpretation admitted ready).meaning.kernel input region)]
  rw [← ENNReal.mul_add, balance, ENNReal.mul_one]

/-- The convergence bound where the attempt accepts. The counted answer at
budget `count` is short of the loop's answer by at most the exhaustion mass,
which for a rejection attempt of success `p` is `(1 - p)^count`. -/
@[trust_claim] theorem loop_le_retry_add_exhaustion {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (admitted : attempt.admitted = true) (ready : Meaning.LoopReady result interpretation.meaning)
    (count : Nat) (input : Env base context)
    (accepts : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ))
    {region : Set (ty.denote base)} (measurable : result.space.Measurable region) :
    ENNReal.le ((loop result interpretation admitted ready).meaning.kernel input region)
      (ENNReal.add (retryAccepted result (retry result interpretation count) input region)
        (ENNReal.pow (retryWeight result interpretation input) count)) := by
  rw [loop_eq_retry_add_residual result interpretation admitted ready count input accepts
    measurable]
  refine ENNReal.add_le_add_left ?_ _
  have whole : ENNReal.le ((loop result interpretation admitted ready).meaning.kernel input region)
      ENNReal.one := by
    refine ENNReal.le_trans (Measure.mono _ (Set.subset_univ region)) ?_
    rw [((loop result interpretation admitted ready).probability input).univ_eq_one]
    exact ENNReal.le_refl _
  refine ENNReal.le_trans (ENNReal.mul_le_mul_left whole _) ?_
  rw [ENNReal.mul_one]
  exact ENNReal.le_refl _

end Interpretation
end RePPL.Ch.Semantics
