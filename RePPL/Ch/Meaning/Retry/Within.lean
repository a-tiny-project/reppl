module

public import RePPL.Ch.Surface.Derived.RetryWithin
public import RePPL.Ch.Meaning.Fix.StateLoop
meta import Trust.Claim

/-!
# Bounded retry

`retryWithin fuel attempt` runs at most `fuel` attempts and returns `inl ()`
on exhaustion. It is the state loop over the fuel whose step is `withinStep`,
so its rule is STATE-LOOP's on every fuel at every environment of the region.
At zero fuel the step returns exhaustion without drawing.
At positive fuel it draws afresh, continuing with one less fuel on rejection
and returning the accepted payload otherwise.

`retryWithin_get` identifies its meaning with `withinLaw`. That law is a
probability at every fuel (`withinLaw_probability`), so the bounded retry
promotes wherever its fuel and attempt are safe, including an always-rejecting
attempt (`Safe.promote_retryWithin`).

Source fuel counts attempts. The existing native budget counts state-loop
steps: all-reject fuel `f` needs `f + 1` steps to return the program's exhaustion
value, including the terminal zero-fuel check. Native budget exhaustion is a
separate outcome. The supplied budget is unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.Within

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}

/-- Promoted bounded retry is the canonical state-loop construction. -/
@[trust_claim] theorem promote_retryWithin_stateLoop (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty))) :
    Syntax.Core.Phrase.promote (Surface.Derived.RetryWithin.retryWithin fuel attempt) =
      Syntax.Core.Code.stateLoop fuel (Surface.Derived.RetryWithin.withinStep attempt) :=
  rfl

noncomputable def withinLaw
    (law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit ty))).Carrier) :
    Nat → (SFinite.object (Space.Types.space (.sum .unit ty))).Carrier
  | 0 => SFinite.unit _ (Sum.inl ())
  | fuel + 1 =>
      SFinite.bind (Space.Monad.Laws.embed .prob _ law)
        (Space.copair (Hom.constant _ _ (withinLaw law fuel))
          (Hom.comp (SFinite.unit _) (Space.inr _ _)))

/-! ### The independent step -/

@[trust_claim] theorem within_source_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region)
    (tag : Hom (region.extend .nat).space (Space.Types.space (.sum .unit .nat))) :
    ∃ sourceSafe : Safe (Surface.Derived.RetryWithin.withinSource attempt) ((region.extend .nat).rightCases tag),
      ∀ point,
        Safe.meaningOn (Surface.Derived.RetryWithin.withinSource attempt) _ sourceSafe point =
          Safe.meaningOn attempt region safe ⟨point.val.2.2, point.property.1⟩ := by
  obtain ⟨once, onceEqual⟩ := Safe.Substitution.weaken_safe attempt
    (extended := region.extend .nat) (fun _ member => member) safe
  obtain ⟨twice, twiceEqual⟩ := Safe.Substitution.weaken_safe (attempt.weaken .nat)
    (extended := (region.extend .nat).rightCases tag) (fun _ member => member.1) once
  exact ⟨twice, fun point => (twiceEqual point).trans (onceEqual _)⟩

/-- The outcome continuation is safe on every region. -/
@[trust_claim] theorem withinOutcome_safe
    {region : Safe.Region (.sum .unit ty :: .nat :: .nat :: context)} :
    Safe (Surface.Derived.RetryWithin.withinOutcome (ty := ty)) region :=
  Safe.sumCases (Safe.var _) (Safe.lift (Safe.ret (Safe.inl (Safe.var _))))
    (Safe.lift (Safe.ret (Safe.inr (Safe.inr (Safe.var _)))))

/-- The value-level fuel split is safe on every region. -/
@[trust_claim] theorem withinSplit_safe {region : Safe.Region (.nat :: context)} :
    Safe (Surface.Derived.RetryWithin.withinSplit (context := context)) region :=
  Safe.iteOn (Safe.binary _ (Safe.var _) (Safe.nat _)) (Safe.inl Safe.unit)
    (Safe.inr (Safe.binary _ (Safe.var _) (Safe.nat _)))

@[trust_claim] theorem withinStep_safe
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region) :
    Safe (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat) := by
  obtain ⟨sourceSafe, _⟩ := within_source_safe attempt safe
    (Safe.meaningOn Surface.Derived.RetryWithin.withinSplit (region.extend .nat) withinSplit_safe)
  exact Safe.sumCases withinSplit_safe (Safe.lift (Safe.ret (Safe.inr (Safe.inl Safe.unit))))
    (Safe.Meaning.bind_safe _ _ sourceSafe withinOutcome_safe)

/-- Rejection continues at the predecessor fuel, at every point. -/
private theorem withinReject_apply
    {region : Safe.Region (.unit :: .sum .unit ty :: .nat :: .nat :: context)}
    (safe : Safe (Surface.Derived.RetryWithin.withinReject (ty := ty) (context := context)) region)
    (point : region.space.Carrier) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinReject region safe point =
      SFinite.unit _ (Sum.inl point.val.2.2.1) := by
  show Safe.meaningOn (Syntax.Core.Phrase.lift (.ret (.inl (.var (.tail (.tail .head)))))) region
      safe point = _
  rw [Safe.lift_apply, Safe.ret_apply, Safe.inlOn_apply _ _ (Safe.var _), Safe.varOn_apply]
  exact SFinite.ofProbability_pure _

/-- Acceptance returns the payload, at every point. -/
private theorem withinAccept_apply
    {region : Safe.Region (ty :: .sum .unit ty :: .nat :: .nat :: context)}
    (safe : Safe (Surface.Derived.RetryWithin.withinAccept (ty := ty) (context := context)) region)
    (point : region.space.Carrier) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinAccept region safe point =
      SFinite.unit _ (Sum.inr (Sum.inr point.val.1)) := by
  show Safe.meaningOn (Syntax.Core.Phrase.lift (.ret (.inr (.inr (.var .head))))) region safe
      point = _
  rw [Safe.lift_apply, Safe.ret_apply, Safe.inrOn_apply _ _ (Safe.inr (Safe.var _)),
    Safe.inrOn_apply _ _ (Safe.var _), Safe.varOn_apply]
  exact SFinite.ofProbability_pure _

/-- Zero fuel returns exhaustion, at every point. -/
private theorem withinExhausted_apply {region : Safe.Region (.unit :: .nat :: context)}
    (safe : Safe (Surface.Derived.RetryWithin.withinExhausted (ty := ty) (context := context))
      region)
    (point : region.space.Carrier) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinExhausted region safe point =
      SFinite.unit _ (Sum.inr (Sum.inl ())) := by
  show Safe.meaningOn (Syntax.Core.Phrase.lift (.ret (.inr (.inl .unit)))) region safe point = _
  rw [Safe.lift_apply, Safe.ret_apply, Safe.inrOn_apply _ _ (Safe.inl Safe.unit),
    Safe.inlOn_apply _ _ Safe.unit, Safe.unitOn_apply]
  exact SFinite.ofProbability_pure _

/-- The fuel test reads whether the fuel is zero. -/
private theorem withinCondition_apply {region : Safe.Region (.nat :: context)}
    (safe : Safe
      (Syntax.Core.Phrase.binary (context := .nat :: context) .natEq (.var .head) (.nat 0)) region)
    (point : region.space.Carrier) :
    Safe.meaningOn _ region safe point = Nat.beq point.val.1 0 := by
  rw [Safe.binaryOn_apply _ _ _ safe (Safe.var _) (Safe.nat _), Safe.varOn_apply, Safe.natOn_apply]
  all_goals rfl

/-- The predecessor reads one less fuel. -/
private theorem withinPredecessor_apply {region : Safe.Region (.nat :: context)}
    (safe : Safe
      (Syntax.Core.Phrase.binary (context := .nat :: context) .natSub (.var .head) (.nat 1)) region)
    (point : region.space.Carrier) :
    Safe.meaningOn _ region safe point = Nat.sub point.val.1 1 := by
  rw [Safe.binaryOn_apply _ _ _ safe (Safe.var _) (Safe.nat _), Safe.varOn_apply, Safe.natOn_apply]
  all_goals rfl

/-- The step returns the predecessor on rejection. -/
@[trust_claim] theorem withinOutcome_reject
    (region : Safe.Region (.sum .unit ty :: .nat :: .nat :: context))
    (safe : Safe (Surface.Derived.RetryWithin.withinOutcome (ty := ty)) region)
    (point : region.space.Carrier) (rejected : Sum.isLeft point.val.1 = true) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinOutcome region safe point =
      SFinite.unit _ (Sum.inl point.val.2.1) := by
  obtain ⟨_, outcome⟩ : ∃ empty, point.val.1 = Sum.inl empty := by
    cases tagged : point.val.1 with
    | inl empty => exact ⟨empty, rfl⟩
    | inr _ => rw [tagged] at rejected; cases rejected
  exact (Safe.Region.sumCasesOn_left _ _ _ safe (Safe.var _)
      (Safe.lift (Safe.ret (Safe.inl (Safe.var _)))) point
      ((Safe.varOn_apply _ _ _).trans outcome)).trans
    (withinReject_apply _ _)

/-- The step returns the accepted payload as a terminal result. -/
@[trust_claim] theorem withinOutcome_accept
    (region : Safe.Region (.sum .unit ty :: .nat :: .nat :: context))
    (safe : Safe (Surface.Derived.RetryWithin.withinOutcome (ty := ty)) region)
    (point : region.space.Carrier) (value : (Space.Types.space ty).Carrier)
    (accepted : point.val.1 = Sum.inr value) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinOutcome region safe point =
      SFinite.unit _ (Sum.inr (Sum.inr value)) :=
  (Safe.Region.sumCasesOn_right _ _ _ safe (Safe.var _)
      (Safe.lift (Safe.ret (Safe.inr (Safe.inr (Safe.var _))))) point
      ((Safe.varOn_apply _ _ _).trans accepted)).trans
    (withinAccept_apply _ _)

/-- The value-level fuel split selects its exhausted arm at zero. -/
@[trust_claim] theorem withinSplit_zero {region : Safe.Region context}
    (safe : Safe (Surface.Derived.RetryWithin.withinSplit (context := context))
      (region.extend .nat))
    (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinSplit (region.extend .nat) safe
        ⟨((0 : Nat), outer), member⟩ = Sum.inl () :=
  (Safe.Region.iteOn_true _ _ _ safe (Safe.binary _ (Safe.var _) (Safe.nat _)) (Safe.inl Safe.unit)
      _ (withinCondition_apply _ _)).trans
    ((Safe.inlOn_apply _ _ Safe.unit _).trans (congrArg Sum.inl (Safe.unitOn_apply _ _)))

/-- The value-level fuel split selects the predecessor at successor fuel. -/
@[trust_claim] theorem withinSplit_succ {region : Safe.Region context}
    (safe : Safe (Surface.Derived.RetryWithin.withinSplit (context := context))
      (region.extend .nat))
    (fuel : Nat) (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    Safe.meaningOn Surface.Derived.RetryWithin.withinSplit (region.extend .nat) safe
        ⟨(fuel + 1, outer), member⟩ = Sum.inr fuel :=
  (Safe.Region.iteOn_false _ _ _ safe (Safe.binary _ (Safe.var _) (Safe.nat _))
      (Safe.inr (Safe.binary _ (Safe.var _) (Safe.nat _))) _ (withinCondition_apply _ _)).trans
    ((Safe.inrOn_apply _ _ (Safe.binary _ (Safe.var _) (Safe.nat _)) _).trans
      (congrArg Sum.inr (withinPredecessor_apply _ _)))

@[trust_claim] theorem within_step_zero
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context}
    (safe : Safe (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat))
    (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    Safe.meaningOn (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat) safe
        ⟨((0 : Nat), outer), member⟩ = SFinite.unit _ (Sum.inr (Sum.inl ())) :=
  (Safe.Region.sumCasesOn_left _ _ _ safe withinSplit_safe
      (Safe.lift (Safe.ret (Safe.inr (Safe.inl Safe.unit)))) _
      (withinSplit_zero withinSplit_safe outer member)).trans
    (withinExhausted_apply _ _)

@[trust_claim] theorem within_step_succ
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region)
    (stepSafe : Safe (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat))
    (fuel : Nat) (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    Safe.meaningOn (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat) stepSafe
        ⟨(fuel + 1, outer), member⟩ =
      SFinite.bind
        (Space.Monad.Laws.embed .prob _ (Safe.meaningOn attempt region safe ⟨outer, member⟩))
        (Space.copair (Hom.constant _ _ (SFinite.unit _ (Sum.inl fuel)))
          (Hom.comp (SFinite.unit _) (Hom.comp (Space.inr _ _) (Space.inr _ _)))) := by
  obtain ⟨sourceSafe, sourceEqual⟩ := within_source_safe attempt safe
    (Safe.meaningOn Surface.Derived.RetryWithin.withinSplit (region.extend .nat) withinSplit_safe)
  refine (Safe.Region.sumCasesOn_right _ _ _ stepSafe withinSplit_safe
      (Safe.Meaning.bind_safe _ _ sourceSafe withinOutcome_safe) _
      (withinSplit_succ withinSplit_safe fuel outer member)).trans
    ?_
  refine (Safe.Meaning.bind_embed (Surface.Derived.RetryWithin.withinSource attempt)
      Surface.Derived.RetryWithin.withinOutcome _ sourceSafe withinOutcome_safe _).trans
    ?_
  refine SFinite.bind_congr (congrArg (Space.Monad.Laws.embed .prob _) (sourceEqual _)) ?_
  intro outcome
  cases outcome with
  | inl _ => exact withinOutcome_reject _ withinOutcome_safe _ rfl
  | inr value => exact withinOutcome_accept _ withinOutcome_safe _ value rfl

/-! ### The rule -/

@[trust_claim] theorem retryWithin_safe (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (fuelSafe : Safe fuel region) (safe : Safe attempt region) :
    Safe (Surface.Derived.RetryWithin.retryWithin fuel attempt) region :=
  Fix.StateLoop.stateFix_safe fuel (Surface.Derived.RetryWithin.withinStep attempt) fuelSafe
    (Safe.Invariant.anyState .nat region) Safe.Invariant.anyState_measurable
    (fun point => point.property) (withinStep_safe attempt safe)
    (Safe.Invariant.anyState_stays (withinStep_safe attempt safe))

/-- A bounded retry's step at one environment, at every fuel. -/
@[reducible] noncomputable def withinStepAt
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region)
    (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    SFinite.FamilyHom (Space.Types.space .nat) (Space.Types.space (.sum .nat (.sum .unit ty))) :=
  Hom.comp
    (Safe.meaningOn (Surface.Derived.RetryWithin.withinStep attempt) (region.extend .nat)
      (withinStep_safe attempt safe))
    ((Space.pair (Hom.identity (Space.Types.space .nat))
        (Hom.constant (Space.Types.space .nat) (Space.Types.environment context) outer)).subtypeLift
      _ (fun _ => member))

/-- The least law of a bounded retry's step at fuel `fuel` is `withinLaw` of the
attempt's law there. -/
@[trust_claim] theorem within_least
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (safe : Safe attempt region)
    (outer : (Space.Types.environment context).Carrier) (member : region outer) :
    ∀ fuel : Nat,
      SFinite.least (SFinite.stateLoop (withinStepAt attempt safe outer member)) fuel =
        withinLaw (Safe.meaningOn attempt region safe ⟨outer, member⟩) fuel
  | 0 => by
      rw [← SFinite.least_unfold, SFinite.stateLoop_operator]
      show SFinite.bind (withinStepAt attempt safe outer member (0 : Nat)) _ = _
      have zero : withinStepAt attempt safe outer member (0 : Nat) =
          SFinite.unit _ (Sum.inr (Sum.inl ())) :=
        within_step_zero attempt (withinStep_safe attempt safe) outer member
      rw [zero]
      exact SFinite.pure_bind _ _
  | fuel + 1 => by
      rw [← SFinite.least_unfold, SFinite.stateLoop_operator]
      show SFinite.bind (withinStepAt attempt safe outer member (fuel + 1 : Nat)) _ = _
      have succ := within_step_succ attempt safe (withinStep_safe attempt safe) fuel outer member
      change withinStepAt attempt safe outer member (fuel + 1 : Nat) = _ at succ
      rw [succ, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl ?_
      intro outcome
      cases outcome with
      | inl _ => exact (SFinite.pure_bind _ _).trans (within_least attempt safe outer member fuel)
      | inr _ => exact SFinite.pure_bind _ _

/-- In each environment the law of a bounded retry is `withinLaw` applied to
the attempt's law and the number of attempts available there. -/
@[trust_claim] theorem retryWithin_get (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context}
    (safe : Safe (Surface.Derived.RetryWithin.retryWithin fuel attempt) region)
    (fuelSafe : Safe fuel region) (attemptSafe : Safe attempt region)
    (point : region.space.Carrier) :
    Safe.meaningOn (Surface.Derived.RetryWithin.retryWithin fuel attempt) region safe point =
      withinLaw (Safe.meaningOn attempt region attemptSafe point)
        (Safe.meaningOn fuel region fuelSafe point) :=
  (Fix.StateLoop.stateFix_get fuel (Surface.Derived.RetryWithin.withinStep attempt) safe fuelSafe
      (Safe.Invariant.anyState .nat region) Safe.Invariant.anyState_measurable
      (fun point => point.property) (withinStep_safe attempt attemptSafe)
      (Safe.Invariant.anyState_stays (withinStep_safe attempt attemptSafe))
      (fun point => withinStepAt attempt attemptSafe point.val point.property) (fun _ _ _ => rfl)
      point).trans
    (within_least attempt attemptSafe point.val point.property _)

/-- A bounded retry's law is a probability at every fuel: the exhausted answer
at zero, and a probability bound into probabilities otherwise. -/
@[trust_claim] theorem withinLaw_probability
    (law : (Space.Monad.laws .prob (Space.Types.space (.sum .unit ty))).Carrier) :
    ∀ fuel, Measure.Measure.IsProbability (withinLaw law fuel).val
  | 0 => SFinite.pure_probability _ _
  | fuel + 1 => by
      refine SFinite.bind_probability _ _ (SFinite.ofProbability_probability law) ?_
      intro outcome
      cases outcome with
      | inl _ => exact withinLaw_probability law fuel
      | inr value => exact SFinite.pure_probability _ _

/-- A bounded retry reports exhaustion as an outcome. Its mass is therefore
one even when every attempt rejects. We can promote it wherever the budget and
attempt are safe. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.promote_retryWithin
    (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    {region : Safe.Region context} (fuelSafe : Safe fuel region)
    (attemptSafe : Safe attempt region) :
    Safe (Syntax.Core.Phrase.promote (Surface.Derived.RetryWithin.retryWithin fuel attempt))
      region := Safe.promoteOn (retryWithin_safe fuel attempt fuelSafe attemptSafe) fun point => by
  rw [retryWithin_get fuel attempt _ fuelSafe attemptSafe point]
  exact withinLaw_probability _ _

/-- A bounded retry everywhere means `withinLaw` of its attempt's global
meaning at its fuel's. -/
@[trust_claim] theorem retryWithin_apply (fuel : Syntax.Core.Phrase context (.val .nat))
    (attempt : Syntax.Core.Phrase context (.code .prob (.sum .unit ty)))
    (safe : Safe (Surface.Derived.RetryWithin.retryWithin fuel attempt) Measure.Set.univ)
    (fuelSafe : Safe fuel Measure.Set.univ) (attemptSafe : Safe attempt Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Surface.Derived.RetryWithin.retryWithin fuel attempt) safe input =
      withinLaw (Safe.Meaning.meaning attempt attemptSafe input)
        (Safe.Meaning.meaning fuel fuelSafe input) := by
  rw [← Safe.Meaning.meaningOn_eq_meaning (Surface.Derived.RetryWithin.retryWithin fuel attempt)
      safe safe ⟨input, trivial⟩,
    ← Safe.Meaning.meaningOn_eq_meaning attempt attemptSafe attemptSafe ⟨input, trivial⟩,
    ← Safe.Meaning.meaningOn_eq_meaning fuel fuelSafe fuelSafe ⟨input, trivial⟩]
  exact retryWithin_get fuel attempt safe fuelSafe attemptSafe ⟨input, trivial⟩

end RePPL.Ch.Meaning.Retry.Within
