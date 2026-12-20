module

public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Meaning.Retry.Within
public import Probability.Measure.Kernel.Rejection.Bounded
meta import Trust.Claim

/-!
# A bounded retry's kernel is a finite prefix of the rejection loop

A bounded retry means, at each environment, `withinLaw` of its attempt's law
at its fuel's value (`retryWithin_get`). Read on the first-order carriers,
that law at fuel `n` is the rejection loop cut after `n` attempts: it exhausts
with the attempt's rejection mass to the `n`, and accepts through the first
`n` terms of the loop (`lawMeasure_withinLaw`). One more fuel rejects once and
then follows the law at the fuel before, or accepts at once, so the proof is an
induction on the fuel against Probability's `retry_prefix_succ`.

On the first-order carriers a bounded retry's kernel is that prefix of its
attempt's kernel (`FirstOrderInterpretation.kernel_retryWithin_apply`).
Its exhaustion mass is geometric, its accepted part is the prefix, and at
positive fuel and positive acceptance mass the accepted part normalizes to the
attempt's normalized accepted part, whatever the fuel.

At a literal fuel the bounded retry is the promoted retry's prefix: the
promoted retry is the supremum of the bounded retries' accepted parts
(`kernel_promote_retry_eq_iSup_retryWithin`), each lies below it, a budget
loses exactly its exhaustion mass times the promoted answer
(`promote_retry_eq_retryWithin_add_residual`), and conditioned on success every
positive budget carries the promoted law (`normalize_retryWithin_eq_promote_retry`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.WithinKernel

open Probability Probability.QuasiBorel

section Within

open Probability.Real

/-- A unit law reads as the point mass at its value's atomic form. -/
theorem lawMeasure_unit {ty : Syntax.Type.Ty} (result : Syntax.FirstOrder ty)
    (value : (Space.Types.space ty).Carrier) :
    FirstOrder.Values.lawMeasure .sfin result (SFinite.unit (Space.Types.space ty) value) =
      Measure.Measure.dirac result.space (Space.Comparison.toAtomic result value) := by
  rw [FirstOrder.Values.lawMeasure_eq .sfin]
  change (SFinite.pure _ value).val.map _ _ = _
  rw [SFinite.pure_val]
  exact Measure.Measure.map_dirac _ _ _

variable {τ : Syntax.Type.Ty} {o : Syntax.FirstOrder τ}
  {law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit τ))).Carrier} {α : Type}
  {source : Measure.Space α} {attempt : Measure.Kernel source (Syntax.FirstOrder.sum .unit o).space}
  {input : α}

/-- One more fuel, read on the first-order carriers, runs the attempt once: a
rejection continues with the law at the fuel before, an acceptance returns its
value. -/
@[trust_claim] theorem lawMeasure_withinLaw_succ (count : Nat) :
    FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (Within.withinLaw law (count + 1)) =
      (FirstOrder.Values.lawMeasure .prob (.sum .unit o) law).bind (Measure.Kernel.copair
        (Measure.Kernel.const _
          (FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (Within.withinLaw law count)))
        (Measure.Kernel.deterministic Sum.inr
          (Measure.MeasurableMap.inr (Measure.Space.discrete Unit) o.space))) := by
  show FirstOrder.Values.lawMeasure .sfin (.sum .unit o)
      (SFinite.bind (Space.Monad.Laws.embed .prob _ law)
        (Space.copair (Hom.constant _ _ (Within.withinLaw law count))
          (Hom.comp (SFinite.unit _) (Space.inr _ _)))) = _
  rw [Kernel.lawMeasure_bind_reading (.sum .unit o) (.sum .unit o) _ _
      (Measure.Kernel.copair
        (Measure.Kernel.const _
          (FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (Within.withinLaw law count)))
        (Measure.Kernel.deterministic Sum.inr
          (Measure.MeasurableMap.inr (Measure.Space.discrete Unit) o.space))),
    FirstOrder.Values.lawMeasure_embed]
  intro value
  cases value with
  | inl rejected =>
      rw [Measure.Kernel.copair_inl, Measure.Kernel.const_apply]
      rfl
  | inr accepted =>
      rw [Measure.Kernel.copair_inr, Measure.Kernel.deterministic_apply]
      refine Eq.trans ?_ (lawMeasure_unit (.sum .unit o) _).symm
      exact congrArg (Measure.Measure.dirac _)
        (congrArg Sum.inr (Space.Comparison.toAtomic_ofAtomic o accepted).symm)

/-- BOUNDED RETRY ON THE CARRIERS. At fuel `n`, `withinLaw` of an attempt's
law, read on the first-order carriers, exhausts with the rejection mass to the
`n` and accepts through the first `n` terms of the rejection loop of a kernel
that gives the attempt's law at the same input. -/
@[trust_claim] theorem lawMeasure_withinLaw
    (same : attempt input = FirstOrder.Values.lawMeasure .prob (.sum .unit o) law) :
    (count : Nat) →
      FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (Within.withinLaw law count) =
        Measure.Measure.add
          (Measure.Measure.smul (ENNReal.pow (Measure.Kernel.rejection attempt input) count)
            (Measure.Measure.dirac (Measure.Space.sum (Measure.Space.discrete Unit) o.space)
              (Sum.inl ())))
          ((Measure.Kernel.prefixApproximant
              (Measure.Kernel.score (Measure.Kernel.rejection attempt)
                (Measure.Kernel.rejection_measurable attempt))
              (Measure.Kernel.accepted attempt) count input).map
            Sum.inr (Measure.MeasurableMap.inr (Measure.Space.discrete Unit) o.space))
  | 0 => by
      show FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (SFinite.unit _ (Sum.inl ())) = _
      rw [ENNReal.pow, Measure.Measure.one_smul, Measure.Kernel.prefixApproximant_zero,
        Measure.Kernel.zero_apply, Measure.Measure.map_zero, Measure.Measure.add_zero]
      exact lawMeasure_unit (.sum .unit o) _
  | count + 1 => by
      rw [lawMeasure_withinLaw_succ (o := o) count, ← same, Measure.Measure.bind_copair,
        Measure.Measure.bind_const, Measure.Measure.bind_deterministic]
      change Measure.Measure.add
          (Measure.Measure.smul (Measure.Kernel.rejection attempt input)
            (FirstOrder.Values.lawMeasure .sfin (.sum .unit o) (Within.withinLaw law count)))
          ((Measure.Kernel.accepted attempt input).map Sum.inr
            (Measure.MeasurableMap.inr (Measure.Space.discrete Unit) o.space)) = _
      rw [lawMeasure_withinLaw same count, Measure.Kernel.retry_prefix_succ, ENNReal.pow,
        Measure.Measure.map_add, Measure.Measure.map_smul, Measure.Measure.smul_add,
        Measure.Measure.smul_smul, Measure.Measure.add_assoc]
      congr 1
      exact Measure.Measure.add_comm _ _

end Within

namespace FirstOrderInterpretation

open Probability.Measure Probability.Measure.Real Probability.Real

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ} {fuel : Syntax.Core.Phrase Γ (.val .nat)}
  {attempt : Syntax.Core.Code Γ .prob (.sum .unit τ)}

/-- A bounded retry is first order wherever its fuel is safe and its attempt
is first order. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryWithin
    (fuelSafe : Safe fuel Measure.Set.univ)
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt) :=
  ⟨Within.retryWithin_safe fuel attempt fuelSafe a.safe⟩

/-- BOUNDED RETRY KERNEL. A bounded retry's kernel at an environment exhausts
with the attempt's rejection mass to the fuel there, and accepts through the
first fuel-many terms of its attempt's rejection loop. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithin_apply
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Measure.add
        (Measure.smul
          (ENNReal.pow (Kernel.rejection a.kernel ρ)
            (Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)))
          (Measure.dirac (Measure.Space.sum (Measure.Space.discrete Unit) o.space) (Sum.inl ())))
        ((Kernel.prefixApproximant
            (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
            (Kernel.accepted a.kernel)
            (Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))
            ρ).map
          Sum.inr (MeasurableMap.inr (Measure.Space.discrete Unit) o.space)) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Within.retryWithin_apply fuel attempt i.safe fuelSafe a.safe]
  exact lawMeasure_withinLaw (o := o)
    ((Safe.FirstOrder.FirstOrderInterpretation.kernel_apply a ρ).trans rfl) _

/-- A bounded retry exhausts its fuel with geometric rejection mass. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryWithin_exhausted
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Kernel.rejection a.kernel ρ)
        (Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) := by
  have measurable : (Measure.Space.sum (Measure.Space.discrete Unit) o.space).Measurable
      (Sum.elim Set.univ (fun _ => False)) := ⟨(Measure.Space.discrete Unit).univ, o.space.empty⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithin_apply (o := o) i a fuelSafe ρ,
    Measure.add_apply_measurable _ _ measurable, Measure.smul_apply_measurable _ _ measurable,
    Measure.dirac_apply_of_mem _ (Sum.inl ()) measurable True.intro, ENNReal.mul_one,
    Measure.map_apply _ _ _ measurable]
  change ENNReal.add _ (Kernel.prefixApproximant _ _ _ ρ Set.empty) = _
  rw [Measure.empty_apply, ENNReal.add_zero]

/-- A bounded retry is a probability law at every fuel: what it has not
accepted by its fuel it reports as exhaustion. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithin_isProbability
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Measure.IsProbability (i.kernel ρ) := by
  have univ : (Measure.Space.sum (Measure.Space.discrete Unit) o.space).Measurable Set.univ :=
    (Measure.Space.sum (Measure.Space.discrete Unit) o.space).univ
  have balance := Kernel.prefix_mass_eq_one
    (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
    (Kernel.accepted a.kernel)
    (Kernel.retry_conservative (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel)
      (Kernel.accepted a.kernel)
      (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a))
    (Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) ρ
  rw [Kernel.retry_residual, Measure.smul_apply_measurable _ _ e.space.univ,
    Measure.dirac_apply_univ, ENNReal.mul_one] at balance
  refine ⟨?_⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithin_apply (o := o) i a fuelSafe ρ,
    Measure.add_apply_measurable _ _ univ, Measure.smul_apply_measurable _ _ univ,
    Measure.dirac_apply_univ, ENNReal.mul_one, Measure.map_apply _ _ _ univ]
  change ENNReal.add _ (Kernel.prefixApproximant _ _ _ ρ Set.univ) = _
  rw [ENNReal.add_comm]
  exact balance

/-- A bounded retry's accepted part is the fuel-long prefix of its attempt's
rejection loop. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Kernel.accepted i.kernel ρ =
      Kernel.prefixApproximant
        (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
        (Kernel.accepted a.kernel)
        (Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) ρ := by
  have rejected (weight : ENNReal) :
      (Measure.smul weight
              (Measure.dirac (Measure.Space.sum (Measure.Space.discrete Unit) o.space)
                (Sum.inl ()))).comap
            (MeasurableEmbedding.inr (Measure.Space.discrete Unit) o.space) =
          Measure.zero o.space := by
    apply Measure.ext
    intro region measurable
    have image := (MeasurableEmbedding.inr (Measure.Space.discrete Unit) o.space).image_measurable
      region measurable
    rw [Measure.comap_apply _ _ measurable, Measure.smul_apply_measurable _ _ image,
      Measure.dirac_apply_of_not_mem _ _ image (fun ⟨_, _, impossible⟩ => nomatch impossible),
      ENNReal.mul_zero, Measure.zero_apply]
  change (i.kernel ρ).comap (MeasurableEmbedding.inr (Measure.Space.discrete Unit) o.space) = _
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithin_apply (o := o) i a fuelSafe ρ,
    Measure.comap_add, rejected, Measure.zero_add]
  exact Measure.comap_map _ (MeasurableEmbedding.inr (Measure.Space.discrete Unit) o.space)

/-- Positive fuel and positive acceptance mass make a bounded retry's accepted
part normalizable. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryWithin_success_normalizable
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) {count : Nat}
    (fuelAt : Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) =
      count + 1)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    Measure.IsNormalizable (Kernel.accepted i.kernel ρ) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin (o := o) i a fuelSafe ρ, fuelAt]
  exact Kernel.retry_prefix_normalizable _ _ _
    (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) count ρ positive

/-- BOUNDED RETRY SUCCESS. Normalizing a bounded retry's accepted part, at
positive fuel and positive acceptance mass, recovers its attempt's normalized
accepted part, whatever the fuel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryWithin_normalize_success
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin fuel attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (fuelSafe : Safe fuel Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Γ) {count : Nat}
    (fuelAt : Safe.Meaning.meaning fuel fuelSafe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) =
      count + 1)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    Measure.normalize (Kernel.accepted i.kernel ρ)
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithin_success_normalizable (o := o) i a
          fuelSafe ρ fuelAt positive) =
      Measure.normalize (Kernel.accepted a.kernel ρ)
        (Kernel.retry_exit_normalizable (Kernel.rejection a.kernel)
          (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
          (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ positive) := by
  have prefixed :=
    Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin (o := o) i a fuelSafe ρ
  rw [fuelAt] at prefixed
  have transported : ∀ (measure : Measure o.space)
      (equal : measure =
        Kernel.prefixApproximant
          (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
          (Kernel.accepted a.kernel) (count + 1) ρ)
      (normalizable : Measure.IsNormalizable measure),
      Measure.normalize measure normalizable =
        Measure.normalize (Kernel.accepted a.kernel ρ)
          (Kernel.retry_exit_normalizable (Kernel.rejection a.kernel)
            (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
            (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ
            positive) := by
    intro measure equal normalizable
    subst equal
    exact Kernel.normalize_retry_prefix_eq_normalize_exit _ _ _
      (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) count ρ positive
  exact transported _ prefixed _

/-! ### Bounded retries against the promoted retry

At a literal fuel the bounded retry is the promoted retry's prefix: each
further attempt adds the paths that succeed at it, the promoted retry is their
supremum, and cutting it at a budget loses exactly the budget's exhaustion mass
times its own answer. Conditioned on success, every positive budget already
carries the promoted retry's law. -/

/-- A bounded retry at a literal fuel is first order wherever its attempt is. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (count : Nat)
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.RetryWithin.retryWithin (.nat count) attempt) :=
  Safe.FirstOrder.FirstOrderInterpretation.retryWithin (o := o) (fuel := .nat count) (Safe.nat _) a

/-- At fuel zero a bounded retry exhausts at once. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithinAt_zero
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) 0 a).kernel ρ =
      Measure.dirac (Measure.Space.sum (Measure.Space.discrete Unit) o.space) (Sum.inl ()) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Within.retryWithin_apply (.nat 0) attempt
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) 0 a).safe (Safe.nat _)
      a.safe,
    Safe.Rules.nat_apply]
  exact lawMeasure_unit (.sum .unit o) _

/-- One more fuel runs the attempt once more: a rejection continues with the
bounded retry at the fuel before, an acceptance returns its value. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retryWithinAt_succ
    (count : Nat) (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a).kernel ρ =
      (a.kernel ρ).bind (Kernel.copair
        (Kernel.const _
          ((Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel ρ))
        (Kernel.deterministic Sum.inr
          (MeasurableMap.inr (Measure.Space.discrete Unit) o.space))) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a) ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a) ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply a ρ,
    Within.retryWithin_apply (.nat (count + 1)) attempt
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a).safe
      (Safe.nat _) a.safe,
    Within.retryWithin_apply (.nat count) attempt
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).safe (Safe.nat _)
      a.safe,
    Safe.Rules.nat_apply, Safe.Rules.nat_apply]
  exact lawMeasure_withinLaw_succ (o := o)
    (law := Safe.Meaning.meaning attempt a.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))
    count

/-- A bounded retry's accepted part at a literal fuel is that prefix of its
attempt's rejection loop. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt
    (count : Nat) (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Kernel.accepted (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel
        ρ =
      Kernel.prefixApproximant
        (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
        (Kernel.accepted a.kernel) count ρ :=
  (Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin (o := o)
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a) a (Safe.nat _)
      ρ).trans
    (by rw [Safe.Rules.nat_apply])

/-- On each measurable set the promoted retry is the supremum of the bounded
retries' accepted parts. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq_iSup_retryWithin
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    i.kernel ρ region = ENNReal.iSup fun count =>
      Kernel.accepted
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel ρ
        region := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry (o := o) i a,
    Kernel.loop_eq_iSup_prefixApproximant _ _ _ measurable]
  apply congrArg ENNReal.iSup
  funext count
  rw [Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt (o := o) count a ρ]

/-- Raising a bounded retry's fuel only adds accepted paths. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin_monotone
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) {first second : Nat}
    (included : first ≤ second) (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    {region : Set (τ.denote Carrier.Base.base)} (measurable : o.space.Measurable region) :
    ENNReal.le
      (Kernel.accepted
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) first a).kernel ρ region)
      (Kernel.accepted
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) second a).kernel ρ
        region) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt (o := o) first a ρ,
    Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt (o := o) second a ρ]
  exact Kernel.prefixApproximant_monotone _ _ included ρ region measurable

/-- Every bounded retry's accepted part lies below the promoted retry, so a
counted answer is never more than the promoted retry's. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithin_le_promote_retry
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) (count : Nat)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    ENNReal.le
      (Kernel.accepted
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel ρ region)
      (i.kernel ρ region) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt (o := o) count a ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry (o := o) i a]
  exact Kernel.prefixApproximant_le_loop _ _ count ρ region measurable

/-- Conditioned on success, every positive budget already carries the promoted
retry's law exactly. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.normalize_retryWithin_eq_promote_retry
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) (count : Nat)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Measure.normalize
        (Kernel.accepted
          (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a).kernel ρ)
        (Safe.FirstOrder.FirstOrderInterpretation.retryWithin_success_normalizable (o := o)
          (count := count)
          (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a) a
          (Safe.nat _) ρ (Safe.Rules.nat_apply _ _ _)
          (Safe.FirstOrder.FirstOrderInterpretation.retryAccepts_of_promote (o := o) i a ρ)) =
      i.kernel ρ := by
  have fuelSafe : Safe (Syntax.Core.Phrase.nat (count + 1) : Syntax.Core.Phrase Γ (.val .nat))
      Measure.Set.univ := Safe.nat _
  have fuelAt : Safe.Meaning.meaning
        (Syntax.Core.Phrase.nat (count + 1) : Syntax.Core.Phrase Γ (.val .nat)) fuelSafe
        (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) = count + 1 := Safe.Rules.nat_apply _ _ _
  rw [Safe.FirstOrder.FirstOrderInterpretation.retryWithin_normalize_success (o := o)
      (count := count)
      (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) (count + 1) a) a fuelSafe ρ
      fuelAt (Safe.FirstOrder.FirstOrderInterpretation.retryAccepts_of_promote (o := o) i a ρ),
    Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry (o := o) i a]
  exact (Kernel.loop_retry_eq_normalize (Kernel.rejection a.kernel)
    (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
    (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ
    (Safe.FirstOrder.FirstOrderInterpretation.retryAccepts_of_promote (o := o) i a ρ)).symm

/-- The exact gap. Cutting the promoted retry at a budget loses exactly the
budget's exhaustion mass times the promoted retry's own answer, so a counted
answer is never wrong, only short. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote_retry_eq_retryWithin_add_residual
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) (count : Nat)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    i.kernel ρ region =
      ENNReal.add
        (Kernel.accepted
          (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel ρ region)
        (ENNReal.mul (ENNReal.pow (Kernel.rejection a.kernel ρ) count) (i.kernel ρ region)) := by
  have reconstruct := congrArg (fun measure : Measure o.space => measure region)
    (Kernel.retry_prefix_reconstruct (Kernel.rejection a.kernel)
      (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
      (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) count ρ)
  rw [Measure.smul_apply_measurable _ _ measurable] at reconstruct
  have balance := Kernel.prefix_mass_eq_one
    (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
    (Kernel.accepted a.kernel)
    (Kernel.retry_conservative (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel)
      (Kernel.accepted a.kernel)
      (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a))
    count ρ
  rw [Kernel.retry_residual, Measure.smul_apply_measurable _ _ e.space.univ,
    Measure.dirac_apply_univ, ENNReal.mul_one] at balance
  rw [Safe.FirstOrder.FirstOrderInterpretation.accepted_retryWithinAt (o := o) count a ρ,
    ← reconstruct, Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry (o := o) i a]
  simp only [ENNReal.mul_comm _ (Kernel.loop (Kernel.score (Kernel.rejection a.kernel)
    (Kernel.rejection_measurable a.kernel)) (Kernel.accepted a.kernel) ρ region)]
  rw [← ENNReal.mul_add, balance, ENNReal.mul_one]

/-- The convergence bound. A counted answer at budget `count` is short of the
promoted retry's by at most the exhaustion mass, which for an attempt that
accepts with probability `p` is `(1 - p)^count`. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote_retry_le_retryWithin_add_exhaustion
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) (count : Nat)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    ENNReal.le (i.kernel ρ region)
      (ENNReal.add
        (Kernel.accepted
          (Safe.FirstOrder.FirstOrderInterpretation.retryWithinAt (o := o) count a).kernel ρ region)
        (ENNReal.pow (Kernel.rejection a.kernel ρ) count)) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.promote_retry_eq_retryWithin_add_residual i a count ρ
      measurable]
  refine ENNReal.add_le_add_left ?_ _
  have whole : ENNReal.le (i.kernel ρ region) ENNReal.one := by
    refine ENNReal.le_trans (Measure.mono _ (Set.subset_univ region)) ?_
    rw [(i.kernel_isProbability ρ).univ_eq_one]
    exact ENNReal.le_refl _
  refine ENNReal.le_trans (ENNReal.mul_le_mul_left whole _) ?_
  rw [ENNReal.mul_one]
  exact ENNReal.le_refl _

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Retry.WithinKernel
