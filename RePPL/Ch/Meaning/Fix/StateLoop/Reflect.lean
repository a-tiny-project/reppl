module

public import RePPL.Ch.Meaning.Fix.StateLoop
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.StateLoop

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {state ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}

@[trust_claim] theorem stateFix_held (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region) :
    ∃ (initSafe : Safe init region) (invariant : Safe.Invariant state context),
      invariant.MeasurableOver region ∧
      (∀ point, invariant (Safe.meaningOn init region initSafe point, point.val)) ∧
      ∃ stepSafe : Safe step invariant, ∀ point,
        SFinite.safe
          (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
          (invariant.continues (ty := ty)) point := by
  cases grade <;>
    · obtain ⟨invariant, measurable, roots, child⟩ := Safe.fix_held safe
      have reading := fixChild_opened_dom (Safe.FixScope.root state ty context) _
        (stateBody_omits step) child
      have stepSafe := stateSource_reflect step
        (fixChild_own_dom (Safe.FixScope.root state ty context)
          (Syntax.Core.Code.stateSource step) (stateSource_omits step)
          (Safe.fixRead_bind_source reading))
      refine ⟨Safe.fix_init safe, invariant, measurable, ?_, stepSafe, ?_⟩
      · intro point
        rw [Safe.meaningOn_eq_get]
        exact roots point
      · intro point
        obtain ⟨sourceSafe, sourceEqual⟩ := stateSource_safe step stepSafe
        let continuation := Classical.choose (Safe.fixRead_bind_rest reading)
        have chosen := Classical.choose_spec (Safe.fixRead_bind_rest reading)
        have tailReading := fixChild_opened_dom
          ((Safe.FixScope.root state ty context).cons (.sum state ty)) _ rfl chosen.2.1
        have mass := chosen.2.2 (SFinite.zeroFamily invariant.space (Space.Types.space ty))
          (invariant.entry (result := ty) point)
        change SFinite.safe _ (invariant.body.bindRegion continuation)
          (invariant.entry (result := ty) point) at mass
        rw [fixChild_own_get (Safe.FixScope.root state ty context)
          (Syntax.Core.Code.stateSource step) (stateSource_omits step), ← Safe.meaningOn_eq_get] at mass
        unfold SFinite.safe at mass ⊢
        have lawEqual := congrArg (Space.Monad.Laws.embed _ (Space.Types.space (.sum state ty))).toFun
          (sourceEqual (invariant.entry (result := ty) point))
        change ((Space.Monad.Laws.embed _ (Space.Types.space (.sum state ty))).toFun
          (Safe.meaningOn (Syntax.Core.Code.stateSource step) _ sourceSafe
            (invariant.entry (result := ty) point))).val _ = _ at mass
        rw [lawEqual] at mass
        apply Real.ENNReal.eq_zero_of_le_zero
        rw [← mass]
        apply Measure.Measure.mono
        intro outcome outside member
        apply outside
        cases outcome with
        | inl next =>
            exact stateTail_holds tailReading
              ⟨(Sum.inl next, (invariant.entry (result := ty) point).val), member⟩ next rfl
        | inr done => trivial


def _root_.RePPL.Ch.Meaning.Safe.Invariant.clip {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context) (region : Safe.Region context) : Safe.Invariant state context :=
  fun point => invariant point ∧ region point.2

theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.clip_outer {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context) (region : Safe.Region context)
    {environment : (Space.Types.environment context).Carrier}
    (member : (invariant.clip region).outer environment) : region environment :=
  (Classical.choose_spec member).2

theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.clip_measurableOver_outer
    {state : Syntax.Type.Ty} {context : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context) (region : Safe.Region context)
    (measurable : invariant.MeasurableOver region) :
    (invariant.clip region).MeasurableOver (invariant.clip region).outer := by
  let projection : Hom (invariant.clip region).outer.space region.space :=
    Hom.subtypeLift (invariant.clip region).outer.inclusion _
      (fun point => invariant.clip_outer region point.property)
  have measured :
      (Space.product (Space.Types.space state) (invariant.clip region).outer.space).toMeasurable.Measurable
        (fun point => invariant (point.1, point.2.val)) := by
    intro random accepted
    exact Hom.toMeasurable (Space.productMap (Hom.identity (Space.Types.space state)) projection) @measurable accepted
  unfold Safe.Invariant.MeasurableOver
  have same :
      (fun point : (Space.product (Space.Types.space state) (invariant.clip region).outer.space).Carrier =>
        (invariant.clip region) (point.1, point.2.val)) =
      (fun point => invariant (point.1, point.2.val)) := by
    funext point
    exact propext ⟨And.left, fun member => ⟨member, invariant.clip_outer region point.2.property⟩⟩
  rw [same]
  exact @measured

theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.clip_stays
    {state ty : Syntax.Type.Ty} {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    (invariant : Safe.Invariant state context) (region : Safe.Region context)
    (step : Syntax.Core.Code (state :: context) grade (.sum state ty))
    (stepSafe : Safe step invariant)
    (stays : ∀ point, SFinite.safe
      (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
      (invariant.continues (ty := ty)) point) :
    ∀ point, SFinite.safe
      (Hom.comp (Space.Monad.Laws.embed grade _)
        (Safe.meaningOn step (invariant.clip region)
          (Safe.safe_restrict step (fun _ member => member.1) stepSafe)))
      ((invariant.clip region).continues (ty := ty)) point := by
  intro point
  have previous := stays ⟨point.val, point.property.1⟩
  unfold SFinite.safe at previous ⊢
  change ((Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))).toFun
      (Safe.meaningOn step (invariant.clip region)
        (Safe.safe_restrict step (fun _ member => member.1) stepSafe) point)).val _ = _
  rw [Safe.meaningOn_restrict step (fun _ member => member.1) stepSafe point]
  apply Real.ENNReal.eq_zero_of_le_zero
  rw [← previous]
  apply Measure.Measure.mono
  intro outcome outside member
  apply outside
  cases outcome with
  | inl next => exact ⟨member, point.property.2⟩
  | inr done => trivial

def _root_.RePPL.Ch.Meaning.Safe.Invariant.pullback
    {state state' : Syntax.Type.Ty} {context context' : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context)
    (decode : Hom (Space.Types.environment (state' :: context')) (Space.Types.environment (state :: context)))
    (region : Safe.Region context') : Safe.Invariant state' context' :=
  fun point => region point.2 ∧ invariant (decode point)

theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.pullback_outer
    {state state' : Syntax.Type.Ty} {context context' : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context)
    (decode : Hom (Space.Types.environment (state' :: context')) (Space.Types.environment (state :: context)))
    (region : Safe.Region context') {environment : (Space.Types.environment context').Carrier}
    (member : (invariant.pullback decode region).outer environment) : region environment :=
  (Classical.choose_spec member).1

theorem _root_.RePPL.Ch.Meaning.Safe.Invariant.pullback_measurableOver_outer
    {state state' : Syntax.Type.Ty} {context context' : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context)
    (decode : Hom (Space.Types.environment (state' :: context')) (Space.Types.environment (state :: context)))
    (decodeOuter : Hom (Space.Types.environment context') (Space.Types.environment context))
    (outer : ∀ point, (decode point).2 = decodeOuter point.2)
    (region : Safe.Region context') (measurable : invariant.MeasurableOver invariant.outer) :
    (invariant.pullback decode region).MeasurableOver (invariant.pullback decode region).outer := by
  have frameEq (point : (Space.Types.environment (state' :: context')).Carrier) :
      decode point = ((decode point).1, decodeOuter point.2) := Prod.ext rfl (outer point)
  let projection : Hom (invariant.pullback decode region).outer.space invariant.outer.space :=
    Hom.subtypeLift
      (Hom.comp decodeOuter (invariant.pullback decode region).outer.inclusion) _ (fun point => by
        obtain ⟨current, member⟩ := point.property
        refine ⟨(decode (current, point.val)).1, ?_⟩
        exact (congrArg invariant (frameEq (current, point.val))).mp member.2)
  let paired : Hom
      (Space.product (Space.Types.space state') (invariant.pullback decode region).outer.space)
      (Space.product (Space.Types.space state) invariant.outer.space) :=
    Space.pair
      (Hom.comp (Space.first _ _)
        (Hom.comp decode (Space.productMap (Hom.identity _) (invariant.pullback decode region).outer.inclusion)))
      (Hom.comp projection (Space.second _ _))
  have measured :
      (Space.product (Space.Types.space state') (invariant.pullback decode region).outer.space).toMeasurable.Measurable
        (fun point => invariant ((decode (point.1, point.2.val)).1, decodeOuter point.2.val)) := by
    intro random accepted
    exact Hom.toMeasurable paired @measurable accepted
  unfold Safe.Invariant.MeasurableOver
  have same :
      (fun point : (Space.product (Space.Types.space state') (invariant.pullback decode region).outer.space).Carrier =>
        (invariant.pullback decode region) (point.1, point.2.val)) =
      (fun point => invariant ((decode (point.1, point.2.val)).1, decodeOuter point.2.val)) := by
    funext point
    refine propext ⟨fun member => ?_, fun member => ?_⟩
    · exact (congrArg invariant (frameEq (point.1, point.2.val))).mp member.2
    · exact ⟨invariant.pullback_outer decode region point.2.property,
        (congrArg invariant (frameEq (point.1, point.2.val))).mpr member⟩
  rw [same]
  exact @measured

@[trust_claim] theorem stateFix_held_clipped (init : Syntax.Core.Phrase context (.val state))
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.stateFix init step) region) :
    ∃ (initSafe : Safe init region) (invariant : Safe.Invariant state context),
      invariant.MeasurableOver invariant.outer ∧
      (∀ point, invariant point → region point.2) ∧
      (∀ point, invariant (Safe.meaningOn init region initSafe point, point.val)) ∧
      ∃ stepSafe : Safe step invariant, ∀ point,
        SFinite.safe
          (Hom.comp (Space.Monad.Laws.embed grade _) (Safe.meaningOn step invariant stepSafe))
          (invariant.continues (ty := ty)) point := by
  obtain ⟨initSafe, invariant, measurable, roots, stepSafe, stays⟩ := stateFix_held init step safe
  refine ⟨initSafe, invariant.clip region, invariant.clip_measurableOver_outer region measurable,
    fun _ member => member.2, fun point => ⟨roots point, point.property⟩,
    Safe.safe_restrict step (fun _ member => member.1) stepSafe, ?_⟩
  exact invariant.clip_stays region step stepSafe stays

theorem stateStep_outside
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    {invariant : Safe.Invariant state context}
    (measurable : invariant.MeasurableOver invariant.outer) (safe : Safe step invariant)
    (environment : (Space.Types.environment context).Carrier)
    (current : (Space.Types.space state).Carrier) (nonmember : ¬invariant (current, environment)) :
    stateStep step measurable safe environment current = SFinite.zero _ :=
  SFinite.extendZero_outside (invariant.states_measurable measurable environment) _ current nonmember

end RePPL.Ch.Meaning.Fix.StateLoop
