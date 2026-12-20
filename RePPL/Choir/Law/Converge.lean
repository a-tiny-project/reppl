module

public import RePPL.Choir.Law.Loop
public import RePPL.Ch.Meaning.Retry.Rule
meta import Trust.Claim

@[expose] public section

/-! A retry's budgeted law and its least law.

A retry is the state loop at the unit state whose step is its attempt beneath
the state, `Code.stateLoop .unit (attempt.weaken .unit)`, the promotion of
`HigherOrder.retry attempt`. `accepted law count` is the law its module
computes at `count` attempts (`withinLaw_unitRetry`). At an attempt's own law
it is the `count`-th approximant, from the empty law, of Probability's state loop
whose step is the attempt's law at the environment (`accepted_unroll`). It
rises with the count (`accepted_below`) and with the attempt law
(`accepted_mono`), for any s-finite attempt law, and at an attempt's own law
its supremum on each measurable set is the retry's least law
(`least_retry_apply`), which is the retry's meaning (`meaning_retry_apply`). So
a promoted retry is safe exactly when its attempt is and the accepted mass
rises to one at every environment (`safe_unitRetry_iff`), and its law is then
that limit (`meaning_unitRetry_apply`).

The limit is for repeated attempts from one fixed attempt law. A lowered
attempt composes exactly that law (`moduleLaw_unitRetry`). A module whose
attempt holds another retry reads an attempt law that depends on the budget
too, and only the directly nested retry's rise is proved here
(`accepted_nested_below`). Nothing here bounds the rate of convergence, makes
it uniform over inputs, or speaks of the native runtime.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Converge

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Retry.Rule RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

variable {context : Ctx} {ty : Ty}

/-- An attempt's law read as an s-finite law: the law a lowered attempt
composes. -/
noncomputable abbrev attemptLaw {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Probability.Measure.Set.univ) :
    Hom (environment context) (laws .sfin (space (.sum .unit ty))) :=
  Hom.comp (Laws.embed .prob _) (meaning attempt safe)

/-- The promoted retry is the state loop at the unit state whose step is the
attempt beneath the state. -/
theorem stateLoop_unit_retry (attempt : Code context .prob (.sum .unit ty)) :
    Code.stateLoop .unit (attempt.weaken .unit) =
      Code.promote (Surface.Derived.Retry.retry attempt) :=
  rfl

/-! ### The budgeted law is an approximant -/

/-- A retry's budgeted law at `count` attempts is the `count`-th Kleene
approximant, from the empty law, of the state loop whose step is the attempt's
law at the environment. -/
@[trust_claim] theorem accepted_unroll {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Probability.Measure.Set.univ) (point : (environment context).Carrier) :
    (count : Nat) →
      accepted (attemptLaw safe) count point =
        SFinite.unroll (SFinite.stateLoop (retryStep (meaning attempt safe point))) count ()
  | 0 => rfl
  | count + 1 => by
      rw [SFinite.unroll, SFinite.stateLoop_operator]
      show Laws.bindContext .sfin (attemptLaw safe) (retryKernel (accepted (attemptLaw safe) count))
          point = _
      rw [Laws.bindContext_apply]
      refine congrArg (SFinite.bind _) (Hom.ext fun outcome => ?_)
      cases outcome with
      | inl blank =>
          rw [Loop.retryKernel_inl]
          exact (accepted_unroll safe point count).trans rfl
      | inr value =>
          rw [Loop.retryKernel_inr]
          rfl

/-- One more attempt never loses mass, for any s-finite attempt law. -/
@[trust_claim] theorem accepted_below
    (law : Hom (environment context) (laws .sfin (space (.sum .unit ty)))) :
    (count : Nat) → SFinite.Below (accepted law count) (accepted law (count + 1))
  | 0 => SFinite.zeroFamily_below _
  | count + 1 =>
      fun point set measurable => by
        show Real.ENNReal.le
          ((Laws.bindContext .sfin law (retryKernel (accepted law count)) point).val set)
          ((Laws.bindContext .sfin law (retryKernel (accepted law (count + 1))) point).val set)
        rw [Laws.bindContext_apply, Laws.bindContext_apply]
        show Real.ENNReal.le ((SFinite.bind _ _).val set) ((SFinite.bind _ _).val set)
        rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
          Measure.Measure.bind_apply _ _ @measurable]
        apply Measure.lintegral_mono
        intro outcome
        cases outcome with
        | inl blank => exact accepted_below law count point set @measurable
        | inr value => exact Real.ENNReal.le_refl _

/-- A larger attempt law accepts more at every count. -/
@[trust_claim] theorem accepted_mono
    {first second : Hom (environment context) (laws .sfin (space (.sum .unit ty)))}
    (below : SFinite.Below first second) :
    (count : Nat) → SFinite.Below (accepted first count) (accepted second count)
  | 0 => SFinite.below_refl _
  | count + 1 =>
      fun point set measurable => by
        show Real.ENNReal.le
          ((Laws.bindContext .sfin first (retryKernel (accepted first count)) point).val set)
          ((Laws.bindContext .sfin second (retryKernel (accepted second count)) point).val set)
        rw [Laws.bindContext_apply, Laws.bindContext_apply]
        show Real.ENNReal.le ((SFinite.bind _ _).val set) ((SFinite.bind _ _).val set)
        rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
          Measure.Measure.bind_apply _ _ @measurable]
        refine Real.ENNReal.le_trans (Measure.lintegral_mono _ fun outcome => ?_)
          (Measure.lintegral_mono_measure _ _ _ fun outcomes outcomesMeasurable =>
            below point outcomes @outcomesMeasurable)
        change Real.ENNReal.le
          ((Space.curry (retryKernel (accepted first count)) point outcome).val set)
          ((Space.curry (retryKernel (accepted second count)) point outcome).val set)
        cases outcome with
        | inl blank =>
            rw [Loop.retryKernel_inl, Loop.retryKernel_inl]
            exact accepted_mono below count point set @measurable
        | inr value =>
            rw [Loop.retryKernel_inr, Loop.retryKernel_inr]
            exact Real.ENNReal.le_refl _

/-- A retry whose attempt is itself a retry composes `accepted (accepted inner
count) count`, and that law rises with the count as well. -/
@[trust_claim] theorem accepted_nested_below
    (inner : Hom (environment context) (laws .sfin (space (.sum .unit (.sum .unit ty)))))
    (count : Nat) :
    SFinite.Below (accepted (accepted inner count) count)
      (accepted (accepted inner (count + 1)) (count + 1)) :=
  SFinite.below_trans (accepted_mono (accepted_below inner count) count) (accepted_below _ count)

/-! ### The limit -/

/-- On each measurable set, a retry's least law at an environment is the
supremum of its budgeted laws there. -/
@[trust_claim] theorem least_retry_apply {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Probability.Measure.Set.univ) (point : (environment context).Carrier)
    {set : Measure.Set (space ty).Carrier} (measurable : (space ty).toMeasurable.Measurable set) :
    (SFinite.least (SFinite.stateLoop (retryStep (meaning attempt safe point))) ()).val set =
      Real.ENNReal.iSup fun count => (accepted (attemptLaw safe) count point).val set := by
  rw [SFinite.least_apply (SFinite.stateLoop (retryStep (meaning attempt safe point))) ()
      @measurable]
  exact congrArg Real.ENNReal.iSup
    (funext fun count =>
      congrArg (fun law : SFinite.Law (space ty) => law.val set)
        (accepted_unroll safe point count).symm)

/-- A retry around a safe attempt means, on each measurable set, the supremum
of its budgeted laws. -/
@[trust_claim] theorem meaning_retry_apply {attempt : Code context .prob (.sum .unit ty)}
    (safe : Safe attempt Probability.Measure.Set.univ) (point : (environment context).Carrier)
    {set : Measure.Set (space ty).Carrier} (measurable : (space ty).toMeasurable.Measurable set) :
    (meaning (Surface.Derived.Retry.retry attempt) (retry_safe attempt safe) point).val set =
      Real.ENNReal.iSup fun count => (accepted (attemptLaw safe) count point).val set := by
  have got := retry_get attempt (retry_safe attempt safe) safe ⟨point, trivial⟩
  simp only [← meaning_apply] at got
  rw [got]
  exact least_retry_apply safe point measurable

/-- A promoted retry's attempt is safe: the retry's step is the attempt beneath
the unit state. -/
@[trust_claim] theorem unitRetry_attempt_safe {attempt : Code context .prob (.sum .unit ty)}
    (loop : Safe (Code.stateLoop .unit (attempt.weaken .unit)) Probability.Measure.Set.univ) :
    Safe attempt Probability.Measure.Set.univ :=
  have promoted : Safe (Code.promote (Surface.Derived.Retry.retry attempt))
      Probability.Measure.Set.univ := loop
  retry_attempt_safe attempt promoted.promote_body

/-- A promoted retry is safe exactly when its attempt is and, at every
environment, the mass its budgeted laws accept rises to one. -/
@[trust_claim] theorem safe_unitRetry_iff {attempt : Code context .prob (.sum .unit ty)} :
    Safe (Code.stateLoop .unit (attempt.weaken .unit)) Probability.Measure.Set.univ ↔
      ∃ safe : Safe attempt Probability.Measure.Set.univ,
        ∀ point,
          Real.ENNReal.iSup
              (fun count => (accepted (attemptLaw safe) count point).val Measure.Set.univ) =
            Real.ENNReal.one := by
  constructor
  · intro loop
    have promoted : Safe (Code.promote (Surface.Derived.Retry.retry attempt))
        Probability.Measure.Set.univ := loop
    refine ⟨unitRetry_attempt_safe loop, fun point => ?_⟩
    rw [← meaning_retry_apply (unitRetry_attempt_safe loop) point (space ty).toMeasurable.univ]
    rw [meaning_apply]
    exact (promoted.promote_probability ⟨point, trivial⟩).univ_eq_one
  · intro ⟨safe, mass⟩
    rw [stateLoop_unit_retry]
    exact Safe.promote (retry_safe attempt safe) fun point =>
      ⟨(meaning_retry_apply safe point (space ty).toMeasurable.univ).trans (mass point)⟩

/-- A promoted retry's law is, on each measurable set, the supremum of its
budgeted laws. -/
@[trust_claim] theorem meaning_unitRetry_apply {attempt : Code context .prob (.sum .unit ty)}
    (loop : Safe (Code.stateLoop .unit (attempt.weaken .unit)) Probability.Measure.Set.univ)
    (point : (environment context).Carrier) {set : Measure.Set (space ty).Carrier}
    (measurable : (space ty).toMeasurable.Measurable set) :
    (Laws.embed .prob (space ty)
          (meaning (Code.stateLoop .unit (attempt.weaken .unit)) loop point)).val
        set =
      Real.ENNReal.iSup fun count =>
        (accepted (attemptLaw (unitRetry_attempt_safe loop)) count point).val set :=
  (congrArg (fun law : SFinite.Law (space ty) => law.val set)
      (promote_apply (Surface.Derived.Retry.retry attempt) loop
        (retry_safe attempt (unitRetry_attempt_safe loop)) point)).trans
    (meaning_retry_apply (unitRetry_attempt_safe loop) point measurable)

/-! ### The module -/

/-- A closed retry around a lowered attempt lowers at every budget, and its
module's law is the accepted part of that many attempts of the attempt's own
law, so the theorems above describe it. -/
@[trust_claim] theorem moduleLaw_unitRetry [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {attempt : Code [] .prob (.sum .unit ty)} (lowered : attempt.lowered = true)
    (safe : Safe attempt Probability.Measure.Set.univ) (total : ty.total = true) (budget : Nat) :
    Lower.lowerWithin budget (Code.stateLoop .unit (attempt.weaken .unit)) =
        some (Lower.moduleOf budget (Code.stateLoop .unit (attempt.weaken .unit))) ∧
      Dialect.Module.law ty (Lower.moduleOf budget (Code.stateLoop .unit (attempt.weaken .unit))) =
        some (accepted (attemptLaw safe) budget) :=
  Loop.lowerWithin_law (Loop.withinLaw_unitRetry_lowered (count := budget) lowered safe total)

end RePPL.Choir.Law.Converge
