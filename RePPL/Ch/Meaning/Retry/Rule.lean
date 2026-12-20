module

public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Surface.Derived.Retry
meta import Trust.Claim

/-!
# The retry rule on safe regions

A retry draws an attempt, continues at the unit state when the attempt rejects
(`inl ()`), and returns the value when it accepts (`inr value`). It is the state
loop over the unit state whose step is the attempt (`retry`), so its rule is
STATE-LOOP's on the invariant that pairs the unit state with every environment
of the region where the attempt is safe (`retry_safe`). At each environment the
retry means the least law of the state loop whose step is the attempt's law at
that environment (`retry_get`). Where
every environment accepts with positive probability, that law has mass one and
`promote` of the retry is safe (`promote_retry_safe`). Acceptance is checked
point by point: it need not have a positive lower bound across environments.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.Rule

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}

/-- The outcomes on which an attempt rejects. -/
def retryRejected (ty : Syntax.Type.Ty) : Measure.Set (Space.Types.space (.sum .unit ty)).Carrier :=
  fun outcome => Sum.isLeft outcome = true

/-- The outcomes on which an attempt accepts. -/
def retryAccepted (ty : Syntax.Type.Ty) : Measure.Set (Space.Types.space (.sum .unit ty)).Carrier :=
  fun outcome => Sum.isRight outcome = true

/-- The step of a retry's state loop at one environment: the attempt's law
there, read as a law over continuing at the unit state or returning a value. -/
@[reducible] noncomputable def retryStep
    (law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit ty))).Carrier) :
    SFinite.FamilyHom (Space.Types.space .unit) (Space.Types.space (.sum .unit ty)) :=
  Hom.constant _ _ (Space.Monad.Laws.embed .prob _ law)

/-! ### The rule -/

/-- The attempt beneath the unit state is safe at every state of the region,
with the attempt's meaning at the environment. -/
@[trust_claim] theorem retry_step_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region) :
    ∃ stepSafe : Safe (attempt.weaken .unit) (Safe.Invariant.anyState .unit region),
      ∀ point,
        Safe.meaningOn (attempt.weaken .unit) _ stepSafe point =
          Safe.meaningOn attempt region safe ⟨point.val.2, point.property⟩ := by
  obtain ⟨stepSafe, equal⟩ := Safe.Substitution.weaken_safe attempt (extended := Safe.Invariant.anyState .unit region)
    (fun _ member => member) safe
  exact ⟨stepSafe, equal⟩

/-- RETRY. A retry is safe wherever its attempt is. -/
@[trust_claim] theorem retry_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region) :
    Safe (Surface.Derived.Retry.retry attempt) region := by
  obtain ⟨stepSafe, _⟩ := retry_step_safe attempt safe
  exact Fix.StateLoop.stateFix_safe .unit (attempt.weaken .unit) Safe.unit
    (Safe.Invariant.anyState .unit region) Safe.Invariant.anyState_measurable
    (fun point => point.property) stepSafe (Safe.Invariant.anyState_stays stepSafe)

/-- RETRY, reflected. An attempt is safe wherever its retry is. -/
@[trust_claim] theorem retry_attempt_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe (Surface.Derived.Retry.retry attempt) region) :
    Safe attempt region := by
  obtain ⟨initSafe, invariant, roots, stepSafe⟩ :=
    Fix.StateLoop.stateFix_step_safe .unit (attempt.weaken .unit) safe
  exact (Safe.Substitution.weaken_safe_reflect attempt .unit initSafe roots stepSafe).1

/-- At each environment a retry means the least law of the state loop whose
step is the attempt's law there. -/
@[trust_claim] theorem retry_get
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe (Surface.Derived.Retry.retry attempt) region)
    (attemptSafe : Safe attempt region) (point : region.space.Carrier) :
    Safe.meaningOn (Surface.Derived.Retry.retry attempt) region safe point =
      SFinite.least
        (SFinite.stateLoop (retryStep (Safe.meaningOn attempt region attemptSafe point))) () := by
  obtain ⟨stepSafe, stepEqual⟩ := retry_step_safe attempt attemptSafe
  exact Fix.StateLoop.stateFix_get .unit (attempt.weaken .unit) safe Safe.unit
    (Safe.Invariant.anyState .unit region) Safe.Invariant.anyState_measurable
    (fun point => point.property) stepSafe (Safe.Invariant.anyState_stays stepSafe)
    (fun point => retryStep (Safe.meaningOn attempt region attemptSafe point))
    (fun point current member =>
      (congrArg (Space.Monad.Laws.embed .prob (Space.Types.space (.sum .unit ty))).toFun
        (stepEqual ⟨(current, point.val), member⟩)).symm)
    point

/-- A retry everywhere means the least law of the state loop whose step is its
attempt's global meaning. -/
@[trust_claim] theorem retry_apply
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    (safe : Safe (Surface.Derived.Retry.retry attempt) Measure.Set.univ)
    (attemptSafe : Safe attempt Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Surface.Derived.Retry.retry attempt) safe input =
      SFinite.least (SFinite.stateLoop (retryStep (Safe.Meaning.meaning attempt attemptSafe input)))
        () := by
  rw [← Safe.Meaning.meaningOn_eq_meaning (Surface.Derived.Retry.retry attempt) safe safe
      ⟨input, trivial⟩,
    ← Safe.Meaning.meaningOn_eq_meaning attempt attemptSafe attemptSafe ⟨input, trivial⟩]
  exact retry_get attempt safe attemptSafe ⟨input, trivial⟩

/-- A retry's state loop has mass one when its attempt accepts with positive
probability: the mass still running after `n` steps is the rejection mass to
the `n`th power. -/
@[trust_claim] theorem retry_probability
    (law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit ty))).Carrier)
    (accepts : Real.ENNReal.lt Real.ENNReal.zero (law.val.val (retryAccepted ty))) :
    Measure.Measure.IsProbability (SFinite.least (SFinite.stateLoop (retryStep law)) ()).val := by
  have measurable : (Space.Types.space (.sum .unit ty)).toMeasurable.Measurable
      (retryRejected ty) := Hom.leftRegion_measurable (Hom.identity _)
  have total : law.val.val Measure.Set.univ = Real.ENNReal.one :=
    (SFinite.ofProbability_probability law).univ_eq_one
  have complement : Measure.Set.complement (retryRejected ty) = retryAccepted ty := by
    funext outcome
    apply propext
    cases outcome <;> simp [Measure.Set.complement, retryRejected, retryAccepted]
  have rejectBelow : Real.ENNReal.lt (law.val.val (retryRejected ty)) Real.ENNReal.one := by
    have bounded : Real.ENNReal.le (law.val.val (retryRejected ty)) Real.ENNReal.one := by
      rw [← total]
      exact law.val.val.mono (by intro _ _; trivial)
    have positive : Real.ENNReal.lt Real.ENNReal.zero
        (law.val.val (Measure.Set.complement (retryRejected ty))) := by
      rw [complement]
      exact accepts
    have raised :=
      Real.ENNReal.lt_add_of_finite_of_positive (Real.ENNReal.finite_of_le bounded trivial) positive
    rw [law.val.val.add_complement @measurable, total] at raised
    exact raised
  have rejectedMass : (SFinite.running (retryStep law) 1 ()).val Measure.Set.univ =
      law.val.val (retryRejected ty) :=
    SFinite.running_mass_one (retryStep law) ()
  refine SFinite.least_stateLoop_probability_of_bound (region := Measure.Set.univ)
    (bound := fun state => (SFinite.running (retryStep law) 1 state).val Measure.Set.univ)
    ⟨fun _ _ => total, fun _ _ => ?_⟩ (fun _ _ => Measure.Measure.ae_of_forall fun outcome => ?_)
    (fun _ _ => Real.ENNReal.le_refl _) () trivial ?_
  · apply Measure.Measure.NullSet.mono (Measure.Measure.null_empty _)
    intro outcome escaped
    cases outcome with
    | inl _ => exact escaped trivial
    | inr _ => exact escaped
  · cases outcome with
    | inl _ => exact Real.ENNReal.le_refl _
    | inr _ => trivial
  · show Real.ENNReal.lt ((SFinite.running (retryStep law) 1 ()).val Measure.Set.univ)
      Real.ENNReal.one
    rw [rejectedMass]
    exact rejectBelow

/-- RETRY, promoted. Where every environment's attempt accepts with positive
probability, the retry has mass one there and promotes to a probability law. -/
@[trust_claim] theorem promote_retry_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region)
    (accepts : ∀ point,
      Real.ENNReal.lt Real.ENNReal.zero
        (((Safe.denoteOn attempt region).get safe point).val.val (retryAccepted ty))) :
    Safe (.promote (Surface.Derived.Retry.retry attempt)) region :=
  Safe.promoteOn (retry_safe attempt safe) fun point => by
    rw [retry_get attempt (retry_safe attempt safe) safe point]
    exact retry_probability _ (by rw [Safe.meaningOn_eq_get]; exact accepts point)

end RePPL.Ch.Meaning.Retry.Rule
