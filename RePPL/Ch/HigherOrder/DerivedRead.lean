import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.Retry
import Problib.Measure.Kernel.Composition.Piecewise
import Problib.Measure.Kernel.Rejection.Attempt
import Problib.Measure.Kernel.Rejection.Bounded
import Trust.Claim

set_option autoImplicit false

/-!
# First-order readings of derived programs

Conditioning, the real Uniform and bounded retry are built from constructors,
so their kernels follow from the constructor readings in `FirstOrder`.

- Conditioning a source on a likelihood weights the source's kernel by the
  likelihood's density.
- The real Uniform is restricted Lebesgue volume on the unit interval.
- A bounded retry is geometric exhaustion beside the finite prefix of the
  loop's step operator: retry at the attempt's rejection mass, and exit through
  its accepted part.

The source's or attempt's reading is an argument. Nothing here reads the kernel
semantics.
-/

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Problib.Measure Problib.Measure.Real Problib.Real

variable {Γ : Ctx} {τ : Ty} {e : Semantics.FirstOrderContext Γ}

/-- Binding a source into a score of its draw that returns the draw weights
the source's kernel by the score's density, at any grade of the source. -/
@[trust_claim] theorem kernel_bind_score_ret_apply {grade : Grade} {o : Semantics.FirstOrder τ}
    {source : Code Γ grade τ} {likelihood : Val (τ :: Γ) .nnreal}
    (i : FirstOrderInterpretation e o
      (Code.bind source (.bind (.score likelihood) (.ret (.var (.tail .head))))))
    (sourceMeaning : FirstOrderInterpretation e o source) (pure : Pure likelihood)
    (ρ : Env Semantics.base Γ) :
    i.kernel ρ = (sourceMeaning.kernel ρ).withDensity
      (fun sampled => ENNReal.finite (likelihood.eval Semantics.base pure (sampled, ρ))) := by
  refine (kernel_bind_apply o i ρ).trans ?_
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  rw [Kernel.precomp_apply, kernel_bind_apply (Γ := τ :: Γ)
      (e := Semantics.FirstOrderContext.cons o e) Semantics.FirstOrder.unit _ (sampled, ρ),
    kernel_score_apply _ pure, Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    kernel_ret_eval (value := (.var (.tail .head) : Val (.unit :: τ :: Γ) τ))
      (Semantics.FirstOrder.total o),
    Measure.smul_apply_measurable _ _ setMeasurable, Measure.dirac_apply _ _ setMeasurable]
  classical
  change ENNReal.mul _ (if set sampled then ENNReal.one else ENNReal.zero) = _
  by_cases member : set sampled
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_one]
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_zero]

/-- Conditioning a source weights its kernel by the likelihood's density. -/
@[trust_claim] theorem kernel_condition_apply {o : Semantics.FirstOrder τ} {source : Code Γ .prob τ}
    {likelihood : Val (τ :: Γ) .nnreal}
    (i : FirstOrderInterpretation e o (Code.condition source likelihood))
    (sourceMeaning : FirstOrderInterpretation e o source) (pure : Pure likelihood)
    (ρ : Env Semantics.base Γ) :
    i.kernel ρ = (sourceMeaning.kernel ρ).withDensity
      (fun sampled => ENNReal.finite (likelihood.eval Semantics.base pure (sampled, ρ))) :=
  kernel_bind_score_ret_apply i sourceMeaning pure ρ

/-- The real Uniform is restricted Lebesgue volume on the unit interval. -/
@[trust_claim] theorem kernel_uniformReal_apply {o : Semantics.FirstOrder .real}
    (i : FirstOrderInterpretation e o (Code.uniformReal (context := Γ))) (ρ : Env Semantics.base Γ) :
    i.kernel ρ = restrictedUnit := by
  refine (kernel_bind_ret .unitInterval (i := i) (pure := rfl) (ρ := ρ)
    unitInclusion_measurable).trans ?_
  rw [kernel_uniform_apply]
  exact uniform01_map_unitInclusion

section Retry

variable (result : Semantics.FirstOrder τ) {attempt : Code Γ .prob (.sum .unit τ)}

private theorem outcome_pure (evidence : Semantics.FirstOrder τ) :
    Pure (.var .head : Val (.sum .unit τ :: Γ) (.sum .unit τ)) :=
  Semantics.FirstOrder.total (.sum .unit evidence)

private theorem exhausted_pure (evidence : Semantics.FirstOrder τ) :
    Pure (.inl .unit : Val Γ (.sum .unit τ)) := by
  simp [Pure, Phrase.admitted, Ty.total, Semantics.FirstOrder.total evidence]

private theorem payload_pure (evidence : Semantics.FirstOrder τ) :
    Pure (.inr (.var .head) : Val (τ :: .sum .unit τ :: Γ) (.sum .unit τ)) := by
  simp [Pure, Phrase.admitted, Ty.total, Semantics.FirstOrder.total evidence]

/-- A bounded retry is first order whenever its attempt is. -/
@[trust_claim] theorem retry (a : FirstOrderInterpretation e (.sum .unit result) attempt) :
    (count : Nat) → FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt count)
  | 0 => ⟨(Interpretable.of_pure (exhausted_pure result) :
      Interpretable (.inl .unit : Val Γ (.sum .unit τ)))⟩
  | count + 1 => ⟨⟨a.interpretable, Interpretable.of_pure (outcome_pure result),
      (retry a count).interpretable.rename _, (Interpretable.of_pure (payload_pure result) :
        Interpretable (.inr (.var .head) : Val (τ :: .sum .unit τ :: Γ) (.sum .unit τ)))⟩⟩

/-- One more attempt either retries at the original environment or returns its
payload. -/
@[trust_claim] theorem kernel_retry_succ {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt (count + 1)))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ) :
    i.kernel ρ = (a.kernel ρ).bind
      (Kernel.copair (Kernel.const (Space.discrete Unit) ((retry result a count).kernel ρ))
        (Kernel.deterministic Sum.inr (MeasurableMap.inr (Space.discrete Unit) result.space))) := by
  refine (kernel_bind_apply (Semantics.FirstOrder.sum .unit result) i ρ).trans ?_
  refine congrArg (Measure.bind (a.kernel ρ)) (Kernel.ext fun outcome => ?_)
  rw [Kernel.precomp_apply]
  refine (kernel_sumCases_apply (Γ := .sum .unit τ :: Γ) .unit result _
    ((retry result a count).rename (fun boundVar => .tail (.tail boundVar))
      (Semantics.FirstOrderContext.cons .unit (Semantics.FirstOrderContext.cons (.sum .unit result) e)))
    ⟨(Interpretable.of_pure (payload_pure result) :
      Interpretable (.inr (.var .head) : Val (τ :: .sum .unit τ :: Γ) (.sum .unit τ)))⟩
    (outcome_pure result) (outcome, ρ)).trans ?_
  cases outcome with
  | inl value =>
    cases value
    have retained : Renaming.eval Semantics.base (fun boundVar => .tail (.tail boundVar) :
        Renaming Γ (.unit :: .sum .unit τ :: Γ)) ((), (Sum.inl (), ρ)) = ρ := by
      apply Env.ext
      intro selected boundVar
      simp [Renaming.eval, Var.get]
    exact (kernel_rename_apply _ (retry result a count) _).trans
      (congrArg (retry result a count).kernel retained)
  | inr value => exact kernel_ret_eval (payload_pure result) _ _

/-- A bounded retry's kernel is geometric exhaustion beside the finite prefix of
the loop's step operator at the attempt's rejection mass and accepted part. -/
@[trust_claim] theorem kernel_retry_apply {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt count))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ) :
    i.kernel ρ =
      Measure.add
        (Measure.smul (ENNReal.pow (Kernel.rejection a.kernel ρ) count)
          (Measure.dirac (Space.sum (Space.discrete Unit) result.space) (Sum.inl ())))
        ((Kernel.prefixApproximant
          (Kernel.retry (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
          (Kernel.accepted a.kernel) count ρ).map Sum.inr
            (MeasurableMap.inr (Space.discrete Unit) result.space)) := by
  induction count with
  | zero =>
    refine (kernel_ret_eval (value := (.inl .unit : Val Γ (.sum .unit τ)))
      (exhausted_pure result) i ρ).trans ?_
    rw [ENNReal.pow, Measure.one_smul, Kernel.prefixApproximant_zero, Kernel.zero_apply,
      Measure.map_zero, Measure.add_zero]
    rfl
  | succ count induction =>
    rw [kernel_retry_succ result i a ρ, Measure.bind_copair]
    refine (congr (congrArg Measure.add (Measure.bind_const _ _))
      (Measure.bind_deterministic _ _ _)).trans ?_
    change Measure.add (Measure.smul (Kernel.rejection a.kernel ρ) ((retry result a count).kernel ρ))
      ((Kernel.accepted a.kernel ρ).map Sum.inr
        (MeasurableMap.inr (Space.discrete Unit) result.space)) = _
    rw [induction (retry result a count), Kernel.retry_prefix_succ, ENNReal.pow,
      Measure.map_add, Measure.map_smul, Measure.smul_add, Measure.smul_smul, Measure.add_assoc]
    congr 1
    exact Measure.add_comm _ _

/-- A probability attempt splits all its mass between rejection and its
accepted part. -/
@[trust_claim] theorem retry_conservative
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ) :
    ENNReal.add (Kernel.rejection a.kernel ρ) (Kernel.accepted a.kernel ρ Set.univ) =
      ENNReal.one := by
  let proposal : Measure (Space.sum (Space.discrete Unit) result.space) := a.kernel ρ
  have split := congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) result.space) =>
      measure Set.univ) (Measure.coproduct_decomposition proposal)
  rw [Measure.add_apply_measurable _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) result.space).univ,
    Set.preimage_univ, Set.preimage_univ] at split
  exact split.trans (a.kernel_isProbability ρ).univ_eq_one

/-- A bounded retry exhausts its budget with geometric rejection mass. -/
@[trust_claim] theorem retry_exhausted {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt count))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ) :
    i.kernel ρ (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Kernel.rejection a.kernel ρ) count := by
  have measurable : (Space.sum (Space.discrete Unit) result.space).Measurable
      (Sum.elim Set.univ (fun _ => False)) := ⟨(Space.discrete Unit).univ, result.space.empty⟩
  rw [kernel_retry_apply result i a ρ, Measure.add_apply_measurable _ _ measurable,
    Measure.smul_apply_measurable _ _ measurable,
    Measure.dirac_apply_of_mem _ (Sum.inl ()) measurable True.intro, ENNReal.mul_one,
    Measure.map_apply _ _ _ measurable]
  change ENNReal.add _ (Kernel.prefixApproximant _ _ count ρ Set.empty) = _
  rw [Measure.empty_apply, ENNReal.add_zero]

/-- A bounded retry's accepted part is the finite prefix of its attempt's. -/
@[trust_claim] theorem accepted_retry {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt count))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ) :
    Kernel.accepted i.kernel ρ =
      Kernel.prefixApproximant (Kernel.retry (Kernel.rejection a.kernel)
        (Kernel.rejection_measurable a.kernel)) (Kernel.accepted a.kernel) count ρ := by
  have rejected (weight : ENNReal) : (Measure.smul weight
      (Measure.dirac (Space.sum (Space.discrete Unit) result.space) (Sum.inl ()))).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) result.space) = Measure.zero result.space := by
    apply Measure.ext
    intro region measurable
    have image := (MeasurableEmbedding.inr (Space.discrete Unit) result.space).image_measurable
      region measurable
    rw [Measure.comap_apply _ _ measurable, Measure.smul_apply_measurable _ _ image,
      Measure.dirac_apply_of_not_mem _ _ image (fun ⟨_, _, impossible⟩ => nomatch impossible),
      ENNReal.mul_zero, Measure.zero_apply]
  change (i.kernel ρ).comap (MeasurableEmbedding.inr (Space.discrete Unit) result.space) = _
  rw [kernel_retry_apply result i a ρ, Measure.comap_add, rejected, Measure.zero_add]
  exact Measure.comap_map _ (MeasurableEmbedding.inr (Space.discrete Unit) result.space)

/-- Positive acceptance and a positive budget make a retry's accepted part
normalizable. -/
@[trust_claim] theorem retry_success_normalizable {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt (count + 1)))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    Measure.IsNormalizable (Kernel.accepted i.kernel ρ) := by
  rw [accepted_retry result i a]
  exact Kernel.retry_prefix_normalizable _ _ _ (retry_conservative result a) count ρ positive

/-- Normalizing a bounded retry's accepted part recovers the attempt's normalized
accepted law. The budget must be positive and the acceptance mass nonzero. -/
@[trust_claim] theorem retry_normalize_success {count : Nat}
    (i : FirstOrderInterpretation e (.sum .unit result) (Code.retry attempt (count + 1)))
    (a : FirstOrderInterpretation e (.sum .unit result) attempt) (ρ : Env Semantics.base Γ)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    Measure.normalize (Kernel.accepted i.kernel ρ) (retry_success_normalizable result i a ρ positive) =
      Measure.normalize (Kernel.accepted a.kernel ρ)
        (Kernel.retry_exit_normalizable (Kernel.rejection a.kernel)
          (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
          (retry_conservative result a) ρ positive) := by
  simp only [accepted_retry result i a]
  exact Kernel.normalize_retry_prefix_eq_normalize_exit _ _ _ (retry_conservative result a) count ρ
    positive

end Retry

/-- Positive acceptance at every raw environment: the attempt's accepted part
has positive mass there. -/
abbrev LoopAccepts {o : Semantics.FirstOrder τ} {attempt : Code Γ .prob (.sum .unit τ)}
    (a : FirstOrderInterpretation e (.sum .unit o) attempt) : Prop :=
  ∀ ρ : Env Semantics.base Γ, ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
