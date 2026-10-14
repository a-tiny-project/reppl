import RePPL.Ch.Retry
import RePPL.Ch.Semantics.Renaming
import Problib.Measure.Additive.Comap.Sum
import Problib.Measure.Kernel.Comap
import Problib.Measure.Kernel.Rejection.Bounded
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics
open Problib.Measure Problib.Real

namespace Interpretation

/-- Certify the actual bounded retry program, including its capture-preserving renaming. -/
@[trust_claim] noncomputable def retry {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    (count : Nat) → Interpretation environment (.sum .unit result) (Code.retry attempt count)
  | 0 => ret _ (ValueMeasurable.inl result (ValueMeasurable.unit environment))
  | count + 1 =>
    let extended := FirstOrderContext.cons (.sum .unit result) environment
    interpretation.bind (sumCases .unit result (.var .head) (ValueMeasurable.var extended .head)
      ((retry result interpretation count).rename (FirstOrderContext.cons .unit extended)
        (fun boundVar => .tail (.tail boundVar)))
      (ret _ (ValueMeasurable.inr .unit
        (ValueMeasurable.var (FirstOrderContext.cons result extended) .head))))

/-- Exhaustion at zero budget runs no attempt. -/
@[trust_claim] theorem retry_zero_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context) :
    (retry result interpretation 0).meaning.kernel input =
      Measure.dirac (FirstOrder.space (.sum .unit result)) (Sum.inl ()) := rfl

/-- The next attempt either retries at the original parameters or returns its successful payload. -/
@[trust_claim] theorem retry_bind_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    (retry result interpretation (count + 1)).meaning.kernel input =
      (interpretation.meaning.kernel input).bind
        (Kernel.copair (Kernel.const (Space.discrete Unit) ((retry result interpretation count).meaning.kernel input))
          (Kernel.deterministic Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space))) := by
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
    change (retry result interpretation count).meaning.kernel
      (shift.eval base ((), (Sum.inl (), input))) = _
    have retained : shift.eval base ((), (Sum.inl (), input)) = input := by
      apply Env.ext
      intro selected boundVar
      simp [shift, Renaming.eval, Var.get]
    rw [retained]
    rfl
  | inr value => rfl

/-- The source recurrence separates rejection mass from accepted output measure.
It is the finite retry recurrence, before any conditioning on eventual success. -/
@[trust_claim] theorem retry_succ_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    (retry result interpretation (count + 1)).meaning.kernel input =
      Measure.add
        (Measure.smul
          ((interpretation.meaning.kernel input).comap
            (MeasurableEmbedding.inl (Space.discrete Unit) result.space) Set.univ)
          ((retry result interpretation count).meaning.kernel input))
        (((interpretation.meaning.kernel input).comap
          (MeasurableEmbedding.inr (Space.discrete Unit) result.space)).map
            Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space)) := by
  rw [retry_bind_apply]
  let proposal : Measure (Space.sum (Space.discrete Unit) result.space) :=
    interpretation.meaning.kernel input
  let continuation : Measure (Space.sum (Space.discrete Unit) result.space) :=
    (retry result interpretation count).meaning.kernel input
  change proposal.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuation)
      (Kernel.deterministic Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space))) =
    Measure.add (Measure.smul
      (proposal.comap (MeasurableEmbedding.inl (Space.discrete Unit) result.space) Set.univ)
      continuation)
      ((proposal.comap (MeasurableEmbedding.inr (Space.discrete Unit) result.space)).map
        Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space))
  have decomposition := congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
      measure.bind (Kernel.copair (Kernel.const (Space.discrete Unit) continuation)
        (Kernel.deterministic Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space))))
    (Measure.coproduct_decomposition proposal)
  rw [← decomposition, Measure.add_bind, Measure.bind_map, Measure.bind_map,
    Kernel.copair_precomp_inl, Kernel.copair_precomp_inr,
    Measure.bind_const, Measure.bind_deterministic]

/-- The accepted branch of the actual attempt kernel, before normalization. -/
@[trust_claim] noncomputable def retryAccepted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    Kernel environment.space result.space :=
  interpretation.meaning.kernel.comap (MeasurableEmbedding.inr (Space.discrete Unit) result.space)

/-- Rejection mass of the actual attempt at each captured parameter. -/
@[trust_claim] noncomputable def retryWeight {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context) : ENNReal :=
  interpretation.meaning.kernel.comap
    (MeasurableEmbedding.inl (Space.discrete Unit) result.space) input Set.univ

@[trust_claim] theorem retryWeight_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt) :
    ENNRealMeasurable environment.space (retryWeight result interpretation) :=
  (interpretation.meaning.kernel.comap
    (MeasurableEmbedding.inl (Space.discrete Unit) result.space)).measurable
      (Space.discrete Unit).univ

private theorem retry_step_add {alpha : Type} {space : Space alpha}
    (weight surviving : ENNReal) (failure previous accepted : Measure space) :
    Measure.add (Measure.smul weight (Measure.add (Measure.smul surviving failure) previous)) accepted =
      Measure.add (Measure.smul (ENNReal.mul weight surviving) failure)
        (Measure.add accepted (Measure.smul weight previous)) := by
  rw [Measure.smul_add, Measure.smul_smul, Measure.add_assoc]
  congr 1
  exact Measure.add_comm _ _

/-- Exact source law: geometric exhaustion plus the accepted finite kernel prefix. -/
@[trust_claim] theorem retry_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    (retry result interpretation count).meaning.kernel input =
      Measure.add
        (Measure.smul (ENNReal.pow (retryWeight result interpretation input) count)
          (Measure.dirac (Space.sum (Space.discrete Unit) result.space) (Sum.inl ())))
        ((Kernel.prefixApproximant
          (Kernel.retry (retryWeight result interpretation) (retryWeight_measurable result interpretation))
          (retryAccepted result interpretation) count input).map Sum.inr
            (MeasurableMap.inr (Space.discrete Unit) result.space)) := by
  induction count with
  | zero =>
    rw [retry_zero_apply, ENNReal.pow, Measure.one_smul,
      Kernel.prefixApproximant_zero, Kernel.zero_apply, Measure.map_zero, Measure.add_zero]
    rfl
  | succ count induction =>
    rw [retry_succ_apply]
    change Measure.add (Measure.smul (retryWeight result interpretation input)
      ((retry result interpretation count).meaning.kernel input))
      ((retryAccepted result interpretation input).map Sum.inr
        (MeasurableMap.inr (Space.discrete Unit) result.space)) = _
    rw [induction, Kernel.retry_prefix_succ, ENNReal.pow,
      Measure.map_add, Measure.map_smul]
    exact retry_step_add _ _ _ _ _

/-- Probability-grade attempts account for all rejection and acceptance mass. -/
@[trust_claim] theorem retry_conservative {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (input : Env base context) :
    ENNReal.add (retryWeight result interpretation input)
      (retryAccepted result interpretation input Set.univ) = ENNReal.one := by
  let proposal : Measure (Space.sum (Space.discrete Unit) result.space) :=
    interpretation.meaning.kernel input
  have split := congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
      measure Set.univ) (Measure.coproduct_decomposition proposal)
  rw [Measure.add_apply_measurable _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Set.preimage_univ, Set.preimage_univ] at split
  exact split.trans (interpretation.probability input).univ_eq_one

private theorem failure_event {alpha : Type} (space : Space alpha) (weight : ENNReal)
    (accepted : Measure space) :
    Measure.add (Measure.smul weight (Measure.dirac (Space.sum (Space.discrete Unit) space) (Sum.inl ())))
        (accepted.map Sum.inr (MeasurableMap.inr (Space.discrete Unit) space))
        (Sum.elim Set.univ (fun _ => False)) = weight := by
  have measurable : (Space.sum (Space.discrete Unit) space).Measurable
      (Sum.elim Set.univ (fun _ => False)) := ⟨(Space.discrete Unit).univ, space.empty⟩
  rw [Measure.add_apply_measurable _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Measure.dirac_apply_of_mem _ (Sum.inl ()) measurable True.intro, ENNReal.mul_one,
    Measure.map_apply _ _ _ measurable]
  change ENNReal.add weight (accepted Set.empty) = weight
  rw [Measure.empty_apply, ENNReal.add_zero]

private theorem success_event {alpha : Type} (space : Space alpha) (weight : ENNReal)
    (accepted : Measure space) {region : Set alpha} (measurable : space.Measurable region) :
    Measure.add (Measure.smul weight (Measure.dirac (Space.sum (Space.discrete Unit) space) (Sum.inl ())))
        (accepted.map Sum.inr (MeasurableMap.inr (Space.discrete Unit) space))
        (Sum.elim (fun _ => False) region) = accepted region := by
  have measured : (Space.sum (Space.discrete Unit) space).Measurable
      (Sum.elim (fun _ => False) region) := ⟨(Space.discrete Unit).empty, measurable⟩
  rw [Measure.add_apply_measurable _ _ measured, Measure.smul_apply_measurable _ _ measured,
    Measure.dirac_apply_of_not_mem _ (Sum.inl ()) measured (fun impossible => impossible),
    ENNReal.mul_zero, ENNReal.zero_add, Measure.map_apply _ _ _ measured]
  rfl

/-- The actual Church program exhausts its budget with geometric rejection mass. -/
@[trust_claim] theorem retry_exhausted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    (retry result interpretation count).meaning.kernel input
        (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (retryWeight result interpretation input) count := by
  rw [retry_apply]
  exact failure_event _ _ _

/-- Successful source outcomes are exactly the finite accepted kernel prefix. -/
@[trust_claim] theorem retry_succeeded {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) {region : Set (ty.denote base)}
    (measurable : result.space.Measurable region) :
    (retry result interpretation count).meaning.kernel input
        (Sum.elim (fun _ => False) region) =
      Kernel.prefixApproximant
        (Kernel.retry (retryWeight result interpretation) (retryWeight_measurable result interpretation))
        (retryAccepted result interpretation) count input region := by
  rw [retry_apply]
  exact success_event _ _ _ measurable

/-- Pulling back the successful source branch recovers the entire accepted prefix measure. -/
@[trust_claim] theorem retryAccepted_retry {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context) :
    retryAccepted result (retry result interpretation count) input =
      Kernel.prefixApproximant
        (Kernel.retry (retryWeight result interpretation) (retryWeight_measurable result interpretation))
        (retryAccepted result interpretation) count input := by
  apply Measure.ext
  intro region measurable
  change ((retry result interpretation count).meaning.kernel input).comap
    (MeasurableEmbedding.inr (Space.discrete Unit) result.space) region = _
  rw [Measure.comap_apply _ _ measurable]
  have selected : Set.image (MeasurableEmbedding.inr (Space.discrete Unit) result.space).function region =
      Sum.elim (fun _ => False) region := by
    apply Set.ext
    intro outcome
    cases outcome with
    | inl value =>
      constructor
      · rintro ⟨_, _, impossible⟩
        cases impossible
      · exact False.elim
    | inr value =>
      constructor
      · rintro ⟨other, member, equal⟩
        cases equal
        exact member
      · intro member
        exact ⟨value, member, rfl⟩
  exact (congrArg (fun event => (retry result interpretation count).meaning.kernel input event) selected).trans
    (retry_succeeded result interpretation count input measurable)

/-- Positive acceptance and a positive budget make source success normalizable. -/
@[trust_claim] theorem retry_success_normalizable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context)
    (positive : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    Measure.IsNormalizable (retryAccepted result (retry result interpretation (count + 1)) input) := by
  rw [retryAccepted_retry]
  exact Kernel.retry_prefix_normalizable _ _ _ (retry_conservative result interpretation) count input positive

/-- Conditioning the actual Church program on success preserves the accepted attempt law.
The budget must be positive, and the acceptance mass must be nonzero. -/
@[trust_claim] theorem retry_normalize_success {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    {attempt : context ⊢ Prob (Option ty)}
    (interpretation : Interpretation environment (.sum .unit result) attempt)
    (count : Nat) (input : Env base context)
    (positive : ENNReal.lt ENNReal.zero (retryAccepted result interpretation input Set.univ)) :
    Measure.normalize (retryAccepted result (retry result interpretation (count + 1)) input)
        (retry_success_normalizable result interpretation count input positive) =
      Measure.normalize (retryAccepted result interpretation input)
        (Kernel.retry_exit_normalizable (retryWeight result interpretation)
          (retryWeight_measurable result interpretation) (retryAccepted result interpretation)
          (retry_conservative result interpretation) input positive) := by
  simp only [retryAccepted_retry]
  exact Kernel.normalize_retry_prefix_eq_normalize_exit _ _ _
    (retry_conservative result interpretation) count input positive

end Interpretation
end RePPL.Ch.Semantics
