module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Retry.Rule
public import Probability.Measure.Kernel.Rejection
public import Probability.Measure.Kernel.Sum
public import Probability.Measure.Kernel.Composition.Piecewise
public import Probability.Measure.Kernel.Composition.Bind.Transport
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A retry's kernel is the rejection loop of its attempt

A retry means, at each environment, the least law of the state loop whose step
is the attempt's law there (`retry_get`). Read on the first-order carriers,
that least law is Probability's rejection loop: it retries at the attempt's
rejection mass and exits through the attempt's accepted part
(`lawMeasure_retry`).

The proof sums the paths by the attempt at which they first accept
(`SFinite.least_stateLoop`). The paths that first accept at attempt `n` have
the accepted part scaled by the rejection mass `n` times, on the quasi-Borel
side (`lawMeasure_firstExit_succ`) and in the rejection loop alike
(`retryLoop_exit_succ`).

On the first-order carriers a retry's kernel is that rejection loop of its
attempt's kernel (`FirstOrderInterpretation.kernel_retry`). A retry is
safe wherever its attempt is, so the loop needs no acceptance: where the
attempt rejects surely, it keeps no mass. Its one-step unrolling as a program
has the same kernel, and it lies below every kernel that dominates one
unrolling of itself.

The promoted retry `Code.stateLoop .unit (attempt.weaken .unit)` is first order
exactly where the attempt accepts with positive mass at every raw environment
(`FirstOrderInterpretation.promote_retry_iff`), with the retry's kernel
(`kernel_promote_retry`).
-/

namespace RePPL.Ch.Meaning.Retry.Kernel

open Probability Probability.QuasiBorel

/-- A bind read on the carriers is the law's measure bound against the
continuation's measures at each carried value. -/
@[trust_claim] theorem lawMeasure_bind_reading {τ σ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
    (o' : Syntax.FirstOrder σ) (law : (Space.Monad.laws .sfin (Space.Types.space τ)).Carrier)
    (kernel : Hom (Space.Types.space τ) (SFinite.object (Space.Types.space σ)))
    (reading : Measure.Kernel o.space o'.space)
    (each : ∀ value,
      reading value =
        FirstOrder.Values.lawMeasure .sfin o' (kernel (Space.Comparison.ofAtomic o value))) :
    FirstOrder.Values.lawMeasure .sfin o' (SFinite.bind law kernel) =
      (FirstOrder.Values.lawMeasure .sfin o law).bind reading := by
  apply Measure.Measure.ext
  intro set measurable
  have preimage : (Space.Types.space σ).toMeasurable.Measurable
      (Measure.Set.preimage (Space.Comparison.toAtomic o') set) :=
    FirstOrder.Values.toAtomic_measurable _ measurable
  rw [FirstOrder.Values.lawMeasure_eq .sfin]
  refine (Measure.Measure.map_apply _ _ _ measurable).trans ?_
  change (SFinite.bind law kernel).val (Measure.Set.preimage (Space.Comparison.toAtomic o') set) = _
  rw [SFinite.bind_val, Measure.Measure.bind_apply _ _
      (by exact preimage), Measure.Measure.bind_apply _ _ measurable]
  change Measure.lintegral (Space.Monad.Laws.embed .sfin _ law).val (fun value => (kernel value).val _) = _
  rw [FirstOrder.Values.lintegral_embed o law kernel (by exact preimage)]
  refine Measure.lintegral_congr _ fun value => ?_
  rw [each, FirstOrder.Values.lawMeasure_eq .sfin]
  exact (Measure.Measure.map_apply _ _ _ measurable).symm

section Retry

variable {τ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
  (law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit τ))).Carrier) {α : Type}
  {source : Measure.Space α} (attempt : Measure.Kernel source (Syntax.FirstOrder.sum .unit o).space)
  (input : α)

/-- The retry loop's paths that first accept at attempt `n + 1`: the paths
that first accept at attempt `n`, scaled by the rejection mass. -/
@[trust_claim] theorem retryLoop_exit_succ (count : Nat) :
    (Measure.Kernel.iterate
          (Measure.Kernel.score (Measure.Kernel.rejection attempt)
            (Measure.Kernel.rejection_measurable attempt))
          (count + 1)).comp
        (Measure.Kernel.accepted attempt) input =
      Measure.Measure.smul (Measure.Kernel.rejection attempt input)
        ((Measure.Kernel.iterate
            (Measure.Kernel.score (Measure.Kernel.rejection attempt)
              (Measure.Kernel.rejection_measurable attempt))
            count).comp
          (Measure.Kernel.accepted attempt) input) := by
  rw [Measure.Kernel.iterate_succ, Measure.Kernel.comp_assoc, Measure.Kernel.score_comp_apply]

/-- The retry loop's paths that accept at the first attempt are the accepted
part. -/
@[trust_claim] theorem retryLoop_exit_zero :
    (Measure.Kernel.iterate
          (Measure.Kernel.score (Measure.Kernel.rejection attempt)
            (Measure.Kernel.rejection_measurable attempt))
          0).comp
        (Measure.Kernel.accepted attempt) input = Measure.Kernel.accepted attempt input := by
  rw [Measure.Kernel.iterate_zero, Measure.Kernel.comp_apply, Measure.Kernel.deterministic_apply,
    Measure.Measure.dirac_bind]

variable {o law attempt input}

/-- An outcome's carried reading: nothing on a rejection, the value on an
acceptance. -/
@[trust_claim] theorem lawMeasure_firstExit_zero
    (same : attempt input = FirstOrder.Values.lawMeasure .prob (.sum .unit o) law) :
    FirstOrder.Values.lawMeasure .sfin o (SFinite.firstExit (Rule.retryStep law) 0 ()) =
      Measure.Kernel.accepted attempt input := by
  show FirstOrder.Values.lawMeasure .sfin o
      (SFinite.bind (Space.Monad.Laws.embed .prob _ law)
        (Space.copair (SFinite.zeroFamily _ _) (SFinite.unit _))) = _
  rw [lawMeasure_bind_reading (.sum .unit o) o _ _
      (Measure.Kernel.copair (Measure.Kernel.zero _ _)
        (Measure.Kernel.deterministic (fun value => value) (Measure.MeasurableMap.identity _))),
    FirstOrder.Values.lawMeasure_embed, ← same, Measure.Measure.bind_copair,
    Measure.Measure.bind_zero, Measure.Measure.bind_deterministic, Measure.Measure.map_id,
    Measure.Measure.zero_add, Measure.Kernel.accepted, Measure.Kernel.comap_apply]
  · rfl
  intro value
  cases value with
  | inl rejected =>
      rw [Measure.Kernel.copair_inl]
      show _ = FirstOrder.Values.lawMeasure .sfin o (SFinite.zero _)
      rw [FirstOrder.Values.lawMeasure_eq .sfin]
      exact (Measure.Measure.map_zero _ _).symm
  | inr accepted =>
      rw [Measure.Kernel.copair_inr]
      show _ = FirstOrder.Values.lawMeasure .sfin o
          (SFinite.pure _ (Space.Comparison.ofAtomic o accepted))
      rw [FirstOrder.Values.lawMeasure_eq .sfin]
      change _ = (SFinite.pure _ (Space.Comparison.ofAtomic o accepted)).val.map _ _
      rw [SFinite.pure_val, Measure.Kernel.deterministic_apply]
      refine Eq.trans ?_ (Measure.Measure.map_dirac _ _ _).symm
      rw [Space.Comparison.toAtomic_ofAtomic]

/-- The paths that first accept at attempt `n + 1` reject once, then follow the
paths that first accept at attempt `n`. -/
@[trust_claim] theorem lawMeasure_firstExit_succ
    (same : attempt input = FirstOrder.Values.lawMeasure .prob (.sum .unit o) law) (count : Nat) :
    FirstOrder.Values.lawMeasure .sfin o (SFinite.firstExit (Rule.retryStep law) (count + 1) ()) =
      Measure.Measure.smul (Measure.Kernel.rejection attempt input)
        (FirstOrder.Values.lawMeasure .sfin o
          (SFinite.firstExit (Rule.retryStep law) count ())) := by
  show FirstOrder.Values.lawMeasure .sfin o
      (SFinite.bind (Space.Monad.Laws.embed .prob _ law)
        (Space.copair (SFinite.firstExit (Rule.retryStep law) count) (SFinite.zeroFamily _ _))) = _
  rw [lawMeasure_bind_reading (.sum .unit o) o _ _
      (Measure.Kernel.copair
        (Measure.Kernel.const _
          (FirstOrder.Values.lawMeasure .sfin o (SFinite.firstExit (Rule.retryStep law) count ())))
        (Measure.Kernel.zero _ _)),
    FirstOrder.Values.lawMeasure_embed, ← same, Measure.Measure.bind_copair,
    Measure.Measure.bind_const, Measure.Measure.bind_zero, Measure.Measure.add_zero,
    Measure.Kernel.rejection, Measure.Kernel.comap_apply]
  · rfl
  intro value
  cases value with
  | inl rejected =>
      rw [Measure.Kernel.copair_inl, Measure.Kernel.const_apply]
      rfl
  | inr accepted =>
      rw [Measure.Kernel.copair_inr]
      show _ = FirstOrder.Values.lawMeasure .sfin o (SFinite.zero _)
      rw [FirstOrder.Values.lawMeasure_eq .sfin]
      exact (Measure.Measure.map_zero _ _).symm

/-- The paths that first accept at attempt `n` carry to the rejection loop's
paths that first accept there. -/
@[trust_claim] theorem lawMeasure_firstExit
    (same : attempt input = FirstOrder.Values.lawMeasure .prob (.sum .unit o) law) :
    (count : Nat) →
      FirstOrder.Values.lawMeasure .sfin o (SFinite.firstExit (Rule.retryStep law) count ()) =
        (Measure.Kernel.iterate
            (Measure.Kernel.score (Measure.Kernel.rejection attempt)
              (Measure.Kernel.rejection_measurable attempt))
            count).comp
          (Measure.Kernel.accepted attempt) input
  | 0 => (lawMeasure_firstExit_zero same).trans (retryLoop_exit_zero o attempt input).symm
  | count + 1 => by
      rw [lawMeasure_firstExit_succ same, lawMeasure_firstExit same count,
        retryLoop_exit_succ o attempt input]

/-- RETRY ON THE CARRIERS. A retry's least law, read on the first-order
carriers, is the rejection loop of a kernel that gives the attempt's law at
the same input: it retries at the rejection mass and exits through the
accepted part. -/
@[trust_claim] theorem lawMeasure_retry
    (same : attempt input = FirstOrder.Values.lawMeasure .prob (.sum .unit o) law) :
    FirstOrder.Values.lawMeasure .sfin o
        (SFinite.least (SFinite.stateLoop (Rule.retryStep law)) ()) =
      Measure.Kernel.loop
        (Measure.Kernel.score (Measure.Kernel.rejection attempt)
          (Measure.Kernel.rejection_measurable attempt))
        (Measure.Kernel.accepted attempt) input := by
  rw [SFinite.least_stateLoop, FirstOrder.Values.lawMeasure_eq .sfin, Measure.Kernel.loop_apply]
  change (Measure.Measure.sum fun count =>
    (SFinite.firstExit (Rule.retryStep law) count ()).val).map _ _ = _
  rw [Measure.Measure.map_sum]
  refine congrArg Measure.Measure.sum (funext fun count => ?_)
  rw [← lawMeasure_firstExit same count, FirstOrder.Values.lawMeasure_eq .sfin]
  rfl

end Retry

/-- One unrolling of a retry: run the attempt, retry at the same environment on
a rejection, and return the payload of an acceptance. -/
@[trust_claim, reducible] def retryUnfold {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty}
    (attempt : Syntax.Core.Code Γ .prob (.sum .unit τ)) : Syntax.Core.Code Γ .sfin τ :=
  let again := Surface.Derived.Retry.retry attempt
  ch% do
    let outcome ← attempt
    match outcome with
    | inl rejected => again
    | inr accepted => lift (pure accepted)

namespace FirstOrderInterpretation

open Probability.Measure Probability.Measure.Real Probability.Real

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ} {attempt : Syntax.Core.Code Γ .prob (.sum .unit τ)}

private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryOutcome_pure
    (evidence : Syntax.FirstOrder τ) :
    Syntax.Core.Pure (.var .head : Syntax.Core.Val (.sum .unit τ :: Γ) (.sum .unit τ)) :=
  Syntax.FirstOrder.total (.sum .unit evidence)

private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryPayload_pure
    (evidence : Syntax.FirstOrder τ) :
    Syntax.Core.Pure (.var .head : Syntax.Core.Val (τ :: .sum .unit τ :: Γ) τ) :=
  Syntax.FirstOrder.total evidence

/-- A retry is first order wherever its attempt is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt) :=
  ⟨Rule.retry_safe attempt a.safe⟩

/-- RETRY KERNEL. A retry's kernel is the rejection loop of its attempt's
kernel: it retries at the attempt's rejection mass and exits through its
accepted part. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    i.kernel =
      Kernel.loop (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
        (Kernel.accepted a.kernel) := by
  apply Kernel.ext
  intro ρ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply]
  exact (congrArg (FirstOrder.Values.lawMeasure .sfin o)
      (Rule.retry_apply attempt i.safe a.safe _)).trans
    (lawMeasure_retry (Safe.FirstOrder.FirstOrderInterpretation.kernel_apply a ρ))

/-- A retry's kernel is the sum over rejection counts: `count` rejections
scale the accepted part by the rejection mass to the `count`. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_apply
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.sum fun count =>
      Measure.smul (ENNReal.pow (Kernel.rejection a.kernel ρ) count)
        (Kernel.accepted a.kernel ρ) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retry i a, Kernel.loop_apply]
  apply congrArg Measure.sum
  funext count
  rw [Kernel.comp_apply, Kernel.retry_residual, Measure.smul_bind, Measure.dirac_bind]

/-- A probability attempt splits all its mass between rejection and its
accepted part. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry_conservative
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    ENNReal.add (Kernel.rejection a.kernel ρ) (Kernel.accepted a.kernel ρ Set.univ) =
      ENNReal.one := by
  let proposal : Measure (Space.sum (Space.discrete Unit) o.space) := a.kernel ρ
  have split := congrArg
    (fun measure : Measure (Space.sum (Space.discrete Unit) o.space) => measure Set.univ)
    (Measure.coproduct_decomposition proposal)
  rw [Measure.add_apply_measurable _ _ (Space.sum (Space.discrete Unit) o.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) o.space).univ,
    Measure.map_apply _ _ _ (Space.sum (Space.discrete Unit) o.space).univ, Set.preimage_univ,
    Set.preimage_univ] at split
  exact split.trans (a.kernel_isProbability ρ).univ_eq_one

/-- Where an attempt accepts nothing, it rejects surely: its accepted part is
zero there and its rejection mass is one. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.rejects_surely
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (rejects : ¬ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    Kernel.accepted a.kernel ρ = Measure.zero o.space ∧
      Kernel.rejection a.kernel ρ = ENNReal.one := by
  have empty : Kernel.accepted a.kernel ρ Set.univ = ENNReal.zero :=
    Classical.byContradiction fun nonzero => rejects (ENNReal.zero_lt_iff_ne_zero.mpr nonzero)
  refine ⟨(Measure.eq_zero_iff_univ_eq_zero _).mpr empty, ?_⟩
  have conserved := Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a ρ
  rwa [empty, ENNReal.add_zero] at conserved

/-- Where an attempt accepts nothing, its retry keeps no mass. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_rejected
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (rejects : ¬ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    i.kernel ρ = Measure.zero o.space := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retry i a]
  exact Kernel.Rejection.Necessity.loop_retry_zero_at _ _ _ ρ
    (Safe.FirstOrder.FirstOrderInterpretation.rejects_surely a ρ rejects).1

/-- The retry lies below every kernel that dominates one unrolling of itself.
The candidate is any kernel: no s-finite decomposition, law or probability is
asked of it. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_least
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (candidate : Kernel e.space o.space)
    (prefixed : ∀ (ρ : Syntax.Core.Env Carrier.Base.base Γ)
      (region : Set (τ.denote Carrier.Base.base)),
      o.space.Measurable region →
        ENNReal.le
          (Measure.add (Measure.smul (Kernel.rejection a.kernel ρ) (candidate ρ))
            (Kernel.accepted a.kernel ρ) region)
          (candidate ρ region))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    ENNReal.le (i.kernel ρ region) (candidate ρ region) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retry i a]
  refine Kernel.loop_least _ _ candidate ?_ ρ region measurable
  intro input region measurable
  have bounded := prefixed input region measurable
  rw [Measure.add_apply_measurable _ _ measurable] at bounded
  rw [Kernel.add_apply, Kernel.score_comp_apply, Measure.add_apply_measurable _ _ measurable,
    ENNReal.add_comm]
  exact bounded

/-- One unrolling of a retry is first order wherever its attempt is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryUnfold
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe.FirstOrder.FirstOrderInterpretation e o (Kernel.retryUnfold attempt) :=
  Safe.FirstOrder.FirstOrderInterpretation.bind (o := o) a
    (Safe.FirstOrder.FirstOrderInterpretation.sumCases .unit o
      (Safe.FirstOrder.FirstOrderInterpretation.retryOutcome_pure o)
      ((Safe.FirstOrder.FirstOrderInterpretation.retry a).rename
        (fun boundVar => .tail (.tail boundVar)) _)
      (Safe.FirstOrder.FirstOrderInterpretation.lift (Safe.FirstOrder.FirstOrderInterpretation.ret
        (Safe.FirstOrder.FirstOrderInterpretation.retryPayload_pure o))))

/-- The unrolling runs the retry again at the original environment on a
rejection and returns the payload of an acceptance. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retryUnfold_apply
    (u : Safe.FirstOrder.FirstOrderInterpretation e o (retryUnfold attempt))
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    u.kernel ρ =
      Measure.add (Measure.smul (Kernel.rejection a.kernel ρ) (i.kernel ρ))
        (Kernel.accepted a.kernel ρ) := by
  let rejected : Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons .unit
        (Carrier.Space.FirstOrderContext.cons (.sum .unit o) e))
      o ((Surface.Derived.Retry.retry attempt).rename (fun boundVar => .tail (.tail boundVar))) :=
    i.rename (fun boundVar => .tail (.tail boundVar)) _
  let returned : Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons o
        (Carrier.Space.FirstOrderContext.cons (.sum .unit o) e))
      o (.ret (.var .head)) :=
    Safe.FirstOrder.FirstOrderInterpretation.ret
      (Safe.FirstOrder.FirstOrderInterpretation.retryPayload_pure o)
  let accepted : Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons o
        (Carrier.Space.FirstOrderContext.cons (.sum .unit o) e))
      o (.lift (.ret (.var .head))) := Safe.FirstOrder.FirstOrderInterpretation.lift returned
  have bound : u.kernel ρ =
      (a.kernel ρ).bind (Kernel.copair (Kernel.const _ (i.kernel ρ))
        (Kernel.deterministic (fun value => value) (MeasurableMap.identity o.space))) := by
    refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (Γ := Γ) (left := .prob)
        (right := .sfin) (source := attempt) (Syntax.FirstOrder.sum .unit o) u
        (Safe.FirstOrder.FirstOrderInterpretation.sumCases .unit o
          (Safe.FirstOrder.FirstOrderInterpretation.retryOutcome_pure o) rejected accepted)
        ρ).trans
      ?_
    refine congrArg (Measure.bind (a.kernel ρ)) (Kernel.ext fun outcome => ?_)
    rw [Kernel.precomp_apply]
    refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_sumCases_apply (Γ := .sum .unit τ :: Γ)
        .unit o _ rejected accepted (Safe.FirstOrder.FirstOrderInterpretation.retryOutcome_pure o)
        (outcome, ρ)).trans
      ?_
    simp only [phrase_eval, Syntax.Core.Var.get]
    cases outcome with
    | inl value =>
        cases value
        have retained : Syntax.Binding.Renaming.eval Carrier.Base.base
              (fun boundVar => .tail (.tail boundVar) : Syntax.Binding.Renaming Γ
                (.unit :: .sum .unit τ :: Γ))
              ((), (Sum.inl (), ρ)) = ρ := by
          apply Syntax.Core.Env.ext
          intro selected boundVar
          simp [Syntax.Binding.Renaming.eval, Syntax.Core.Var.get]
        exact (Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply rejected i _).trans
          (congrArg i.kernel retained)
    | inr value =>
        refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_lift_apply accepted _).trans
          ((Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
              (Safe.FirstOrder.FirstOrderInterpretation.retryPayload_pure o) returned _).trans
            ?_)
        simp only [phrase_eval, Syntax.Core.Var.get]
        rfl
  rw [bound, Measure.bind_copair, Measure.bind_const, Measure.bind_deterministic, Measure.map_id]
  rfl

/-- A retry and its one-step unrolling have one kernel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_unfold
    (i : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (u : Safe.FirstOrder.FirstOrderInterpretation e o (retryUnfold attempt)) :
    i.kernel = u.kernel := by
  let a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt :=
    Safe.FirstOrder.FirstOrderInterpretation.source (Γ := Γ) (left := .prob) (right := .sfin)
      (source := attempt) u
  apply Kernel.ext
  intro ρ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retryUnfold_apply u i a ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_retry i a]
  have unfolded := congrArg (fun kernel : Kernel e.space o.space => kernel ρ)
    (Kernel.loop_unfold
      (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
      (Kernel.accepted a.kernel))
  rw [Kernel.add_apply, Kernel.score_comp_apply] at unfolded
  exact unfolded.trans (Measure.add_comm _ _)

/-! ### The promoted retry

`Code.stateLoop .unit (attempt.weaken .unit)` promotes the retry. It is first
order exactly where the attempt accepts with positive mass at every raw
environment (`promote_retry`, `retryAccepts_of_promote`, `promote_retry_iff`),
and its kernel is the retry's (`kernel_promote_retry`). -/

/-- An attempt accepts with positive mass at every raw environment. -/
@[trust_claim] def _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) : Prop :=
  ∀ ρ : Syntax.Core.Env Carrier.Base.base Γ,
    ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)

/-- The promoted retry is first order where its attempt is and accepts with
positive mass at every raw environment: the rejection loop then has mass one. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote_retry
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (accepts : Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a) :
    Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)) :=
  Safe.FirstOrder.FirstOrderInterpretation.promote (body := Surface.Derived.Retry.retry attempt)
    (Safe.FirstOrder.FirstOrderInterpretation.retry a) fun ρ => by
      rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_retry
          (Safe.FirstOrder.FirstOrderInterpretation.retry a) a]
      exact Kernel.loop_retry_isProbability _ _ _
        (Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ (accepts ρ)

/-- The promoted retry's kernel at each raw environment equals the unpromoted
retry's kernel there. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (r : Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) : i.kernel ρ = r.kernel ρ :=
  Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply
    (body := Surface.Derived.Retry.retry attempt) i r ρ

/-- PROMOTED RETRY KERNEL. The promoted retry's kernel is the rejection loop of its
attempt's kernel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    i.kernel =
      Kernel.loop (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
        (Kernel.accepted a.kernel) := by
  apply Kernel.ext
  intro ρ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq i
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_retry
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) a]

/-- A first-order promoted retry's attempt accepts with positive mass at every
raw environment: where it accepted nothing the retry would keep no mass there,
but a promoted kernel has mass one. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.retryAccepts_of_promote
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a := by
  intro ρ
  refine Classical.byContradiction fun rejects => ?_
  have mass := (i.kernel_isProbability ρ).univ_eq_one
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq i
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_rejected
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) a ρ rejects,
    Measure.zero_apply] at mass
  exact ENNReal.one_ne_zero mass.symm

/-- The promoted retry is safe everywhere exactly where its attempt accepts with
positive mass at every raw environment. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote_retry_iff
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt) :
    Safe (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)) Set.univ ↔
      Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a :=
  ⟨fun safe => Safe.FirstOrder.FirstOrderInterpretation.retryAccepts_of_promote ⟨safe⟩ a,
    fun accepts => (Safe.FirstOrder.FirstOrderInterpretation.promote_retry a accepts).safe⟩

/-- The promoted retry's kernel is the sum over rejection counts. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_apply
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.sum fun count =>
      Measure.smul (ENNReal.pow (Kernel.rejection a.kernel ρ) count)
        (Kernel.accepted a.kernel ρ) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq i
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ]
  exact Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_apply
    (Safe.FirstOrder.FirstOrderInterpretation.retry a) a ρ

/-- The promoted retry and the retry's one-step unrolling have one kernel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_unfold
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (u : Safe.FirstOrder.FirstOrderInterpretation e o (retryUnfold attempt)) :
    i.kernel = u.kernel := by
  let a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt :=
    Safe.FirstOrder.FirstOrderInterpretation.source (Γ := Γ) (left := .prob) (right := .sfin)
      (source := attempt) u
  apply Kernel.ext
  intro ρ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq i
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_unfold
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) u]

/-- The promoted retry lies below every kernel that dominates one unrolling of
itself. The candidate is any kernel. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_least
    (i : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.stateLoop .unit (attempt.weaken .unit)))
    (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (candidate : Kernel e.space o.space)
    (prefixed : ∀ (ρ : Syntax.Core.Env Carrier.Base.base Γ)
      (region : Set (τ.denote Carrier.Base.base)),
      o.space.Measurable region →
        ENNReal.le
          (Measure.add (Measure.smul (Kernel.rejection a.kernel ρ) (candidate ρ))
            (Kernel.accepted a.kernel ρ) region)
          (candidate ρ region))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    ENNReal.le (i.kernel ρ region) (candidate ρ region) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_eq i
      (Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ]
  exact Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_least
    (Safe.FirstOrder.FirstOrderInterpretation.retry a) a candidate prefixed ρ measurable

/-- An acceptance moves to any attempt whose kernel is the accepting attempt's
kernel, read at an environment moved there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.of_kernel
    {Δ : Syntax.Core.Ctx} {target : Carrier.Space.FirstOrderContext Δ}
    {moved : Syntax.Core.Code Δ .prob (.sum .unit τ)}
    {a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt}
    (b : Safe.FirstOrder.FirstOrderInterpretation target (.sum .unit o) moved)
    (move : Syntax.Core.Env Carrier.Base.base Δ → Syntax.Core.Env Carrier.Base.base Γ)
    (kernel : ∀ ρ, b.kernel ρ = a.kernel (move ρ))
    (accepts : Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a) :
    Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) b := fun ρ => by
  have held := accepts (move ρ)
  unfold Kernel.accepted at held ⊢
  rw [Kernel.comap_apply] at held ⊢
  rw [kernel ρ]
  exact held

/-- An attempt under a substitution of pure values accepts where the attempt
does. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.subst
    {Δ : Syntax.Core.Ctx} (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (accepts : Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a)
    (target : Carrier.Space.FirstOrderContext Δ)
    (substitution : Syntax.Binding.Substitution Γ Δ)
    (pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Syntax.Core.Pure (substitution boundVar))
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Safe (substitution boundVar) Set.univ) :
    Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o)
      (a.subst target substitution images) :=
  Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.of_kernel _ _
    (fun ρ => Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply _ a pure images ρ) accepts

/-- A retry of any phrase that is an accepting attempt under one substitution of
pure values promotes safely everywhere. Renamings and weakenings are such
substitutions (`Phrase.subst_ofRenaming`), and nested ones compose
(`Phrase.subst_comp`), so one substitution covers every layer above the
attempt. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.promote_subst
    {Δ : Syntax.Core.Ctx} (a : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (accepts : Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts (o := o) a)
    (target : Carrier.Space.FirstOrderContext Δ)
    (substitution : Syntax.Binding.Substitution Γ Δ)
    (pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Syntax.Core.Pure (substitution boundVar))
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Safe (substitution boundVar) Set.univ)
    {moved : Syntax.Core.Code Δ .prob (.sum .unit τ)} (moves : attempt.subst substitution = moved) :
    Safe (Syntax.Core.Code.stateLoop .unit (moved.weaken .unit)) Set.univ := by
  subst moves
  exact (Safe.FirstOrder.FirstOrderInterpretation.promote_retry (a.subst target substitution images)
    (Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.subst a accepts target substitution pure
      images)).safe

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Retry.Kernel
